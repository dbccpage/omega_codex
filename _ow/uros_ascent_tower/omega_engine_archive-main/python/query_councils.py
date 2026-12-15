"""
--- yaml
title: query_councils
file_name: query_councils.py
file_location: ~/anomalon/anomalon_kernel/application/agents/query_councils.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


import psycopg
import os
import sys
from pathlib import Path
from dotenv import load_dotenv

# Calculate REPO_ROOT (assuming this script is in anomalon_kernel/application/agents)
SCRIPT_DIR = Path(__file__).parent.resolve()
REPO_ROOT = SCRIPT_DIR.parent.parent.parent.resolve()
ENV_PATH = REPO_ROOT / ".env"

print(f"Loading .env from: {ENV_PATH}")
load_dotenv(ENV_PATH)

def query_councils():
    try:
        conn = psycopg.connect(
            host=os.getenv("PG_HOST"),
            port=os.getenv("PG_PORT"),
            dbname=os.getenv("PG_DB"),
            user=os.getenv("PG_USER"),
            password=os.getenv("PG_PASSWORD"),
            connect_timeout=5
        )
        
        with conn.cursor() as cur:
            # Fetch essential columns for hierarchy
            # Assuming parent_code maps to council_id of the parent
            query = "SELECT council_id, name, parent_code FROM agents.councils"
            cur.execute(query)
            rows = cur.fetchall()

            # Build lookups
            id_to_name = {}
            parent_to_children = {}

            # First pass: map IDs and organize children
            for r in rows:
                cid, name, pid = r
                id_to_name[cid] = name
                # Handle pid being None or int
                if pid is not None:
                    # parent_code in DB seems to be an integer ID based on prior output
                    try:
                        pid_int = int(pid)
                        if pid_int not in parent_to_children:
                            parent_to_children[pid_int] = []
                        parent_to_children[pid_int].append(name)
                    except ValueError:
                        pass # Ignore non-integer parents if any

            # Determine roots (nodes that are parents but legitimate councils)
            # Actually, simply iterating through all known parents and printing their children is sufficient
            # But let's sort by parent name for readability
            
            sorted_parent_ids = sorted(parent_to_children.keys(), key=lambda k: id_to_name.get(k, str(k)))

            print("\n--- Council Hierarchy ---")
            for pid in sorted_parent_ids:
                pname = id_to_name.get(pid, f"Unknown_ID_{pid}")
                print(f"\n{pname}")
                children = sorted(parent_to_children[pid])
                for child in children:
                    print(f"  - {child}")

    except Exception as e:
        print(f"Error: {e}")

if __name__ == "__main__":
    query_councils()
