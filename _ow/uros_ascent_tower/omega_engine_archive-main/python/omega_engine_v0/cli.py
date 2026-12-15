"""
--- yaml
title: cli
file_name: cli.py
file_location: ~/anomalon/anomalon_kernel/application/services/auth/cli.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Authentication CLI Utilities

Command-line tools for user and API key management.

Usage:
    python -m backend.auth.cli create-user --username admin --email admin@example.com --role admin
    python -m backend.auth.cli create-key --user-id 1 --name "Dev API Key"
    python -m backend.auth.cli list-keys --user-id 1
    python -m backend.auth.cli revoke-key --key-id 1
"""

import argparse
import sys
from datetime import datetime

from sqlalchemy.orm import Session

from backend.auth.api_key_auth import create_api_key, list_user_keys, revoke_api_key
from backend.auth.models import User
from anomalon_kernel.infrastructure.database import get_database_registry


def create_user(db: Session, username: str, email: str, role: str = "developer") -> User:
    """
    Create a new user.

    Args:
        db: Database session
        username: Username (unique)
        email: Email address (unique)
        role: User role (admin, developer, read-only)

    Returns:
        Created User object
    """
    # Check if user already exists
    existing = db.query(User).filter((User.username == username) | (User.email == email)).first()

    if existing:
        raise ValueError(f"User already exists: {existing.username}")

    # Validate role
    valid_roles = ["admin", "developer", "read-only"]
    if role not in valid_roles:
        raise ValueError(f"Invalid role. Must be one of: {', '.join(valid_roles)}")

    # Create user
    user = User(
        username=username,
        email=email,
        role=role,
        is_active=True,
    )

    db.add(user)
    db.commit()
    db.refresh(user)

    return user


def main():
    """CLI entry point."""
    parser = argparse.ArgumentParser(description="Authentication management CLI")
    subparsers = parser.add_subparsers(dest="command", help="Command to execute")

    # create-user command
    user_parser = subparsers.add_parser("create-user", help="Create a new user")
    user_parser.add_argument("--username", required=True, help="Username")
    user_parser.add_argument("--email", required=True, help="Email address")
    user_parser.add_argument(
        "--role", default="developer", choices=["admin", "developer", "read-only"], help="User role"
    )

    # create-key command
    key_parser = subparsers.add_parser("create-key", help="Create API key for user")
    key_parser.add_argument("--user-id", type=int, required=True, help="User ID")
    key_parser.add_argument("--name", help="Key name (optional)")
    key_parser.add_argument("--expires-days", type=int, help="Expiration in days (optional)")

    # list-keys command
    list_parser = subparsers.add_parser("list-keys", help="List user's API keys")
    list_parser.add_argument("--user-id", type=int, required=True, help="User ID")
    list_parser.add_argument("--all", action="store_true", help="Include inactive keys")

    # revoke-key command
    revoke_parser = subparsers.add_parser("revoke-key", help="Revoke an API key")
    revoke_parser.add_argument("--key-id", type=int, required=True, help="API key ID")

    # list-users command
    subparsers.add_parser("list-users", help="List all users")

    args = parser.parse_args()

    if not args.command:
        parser.print_help()
        return

    # Get database session
    with get_database_registry().get_session("auth") as db:
        try:
            if args.command == "create-user":
                user = create_user(db, args.username, args.email, args.role)
                print("\n[OK] Created user:")
                print(f"  User ID: {user.user_id}")
                print(f"  Username: {user.username}")
                print(f"  Email: {user.email}")
                print(f"  Role: {user.role}")
                print("\nNext step: Create API key with:")
                print(f"  python -m backend.auth.cli create-key --user-id {user.user_id} --name 'My API Key'\n")

            elif args.command == "create-key":
                # Verify user exists
                user = db.query(User).filter(User.user_id == args.user_id).first()
                if not user:
                    print(f"[ERROR] User ID {args.user_id} not found")
                    return

                plain_key, api_key = create_api_key(
                    db=db,
                    user_id=args.user_id,
                    name=args.name,
                    expires_in_days=args.expires_days,
                )

                print("\n[OK] Created API key:")
                print(f"  Key ID: {api_key.key_id}")
                print(f"  User: {user.username} ({user.role})")
                print(f"  Name: {api_key.name or '(unnamed)'}")
                print(f"  Expires: {api_key.expires_at or 'Never'}")
                print("\n[INFO] The full API key value is not displayed to avoid leaking it into logs.")
                print(
                    "[WARNING] This API key is sensitive. Handle it securely and do not store it in logs and avoid sharing it with others."
                )
                print("\nTo use this key, retrieve it through your configured secure channel and then:")
                print("  export API_KEY='<paste key here>'")
                print('  curl -H "Authorization: Bearer $API_KEY" http://localhost:8000/api/skills\n')

            elif args.command == "list-keys":
                keys = list_user_keys(db, args.user_id, include_inactive=args.all)

                if not keys:
                    print(f"[INFO] No API keys found for user ID {args.user_id}")
                    return

                print(f"\nAPI keys for user ID {args.user_id}:")
                print(f"{'ID':<6} {'Prefix':<12} {'Name':<20} {'Created':<20} {'Last Used':<20} {'Status':<10}")
                print("-" * 100)

                for key in keys:
                    status = "Active" if key.is_active else "Revoked"
                    if key.expires_at and datetime.utcnow() > key.expires_at:
                        status = "Expired"

                    print(
                        f"{key.key_id:<6} {key.key_prefix:<12} {(key.name or ''):<20} "
                        f"{key.created_at.strftime('%Y-%m-%d %H:%M'):<20} "
                        f"{(key.last_used_at.strftime('%Y-%m-%d %H:%M') if key.last_used_at else 'Never'):<20} "
                        f"{status:<10}"
                    )
                print()

            elif args.command == "revoke-key":
                success = revoke_api_key(db, args.key_id)

                if success:
                    print(f"[OK] Revoked API key ID {args.key_id}")
                else:
                    print(f"[ERROR] API key ID {args.key_id} not found")

            elif args.command == "list-users":
                users = db.query(User).order_by(User.created_at.desc()).all()

                if not users:
                    print("[INFO] No users found")
                    return

                print("\nUsers:")
                print(f"{'ID':<6} {'Username':<20} {'Email':<30} {'Role':<15} {'Status':<10} {'Created':<20}")
                print("-" * 110)

                for user in users:
                    status = "Active" if user.is_active else "Inactive"
                    print(
                        f"{user.user_id:<6} {user.username:<20} {user.email:<30} "
                        f"{user.role:<15} {status:<10} {user.created_at.strftime('%Y-%m-%d %H:%M'):<20}"
                    )
                print()

        except ValueError as e:
            print(f"[ERROR] {e}")
            sys.exit(1)
        except Exception as e:
            print(f"[ERROR] Unexpected error: {e}")
            import traceback

            traceback.print_exc()
            sys.exit(1)


if __name__ == "__main__":
    main()
