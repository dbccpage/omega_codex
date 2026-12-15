---
name: docker-service-containers
description: Configure Docker service containers for CI/CD pipelines including PostgreSQL, Redis, Elasticsearch, and other databases. Use when setting up test infrastructure, debugging container issues, or optimizing CI performance.
---

# Docker Service Containers

Production-ready configurations for Docker service containers in CI/CD pipelines.

## Purpose

Configure reliable, performant service containers for:
- Database testing (PostgreSQL, MySQL, MongoDB)
- Cache layers (Redis, Memcached)
- Search engines (Elasticsearch)
- Message queues (RabbitMQ, Kafka)

## When to Use

- Setting up CI/CD test infrastructure
- Debugging service container failures
- Optimizing test pipeline performance
- Migrating between database versions

## PostgreSQL

### Recommended Configuration

```yaml
services:
  postgres:
    # CRITICAL: Use LTS versions only
    # - postgres:16 (LTS until Nov 2028)
    # - postgres:17 (LTS until Nov 2029)
    # AVOID: postgres:18+ (bleeding edge, breaking changes)
    image: postgres:17

    env:
      POSTGRES_USER: postgres
      POSTGRES_PASSWORD: postgres
      POSTGRES_DB: test_db
      # Optional: Disable fsync for faster tests (NOT for production!)
      POSTGRES_INITDB_ARGS: "--nosync"

    ports:
      - 5432:5432

    # CRITICAL: Health check must specify user
    options: >-
      --health-cmd "pg_isready -U postgres -d test_db"
      --health-interval 10s
      --health-timeout 5s
      --health-retries 5
      --shm-size=256mb

    # Optional: Mount custom init scripts
    volumes:
      - ./scripts/init-db.sql:/docker-entrypoint-initdb.d/init.sql:ro
```

### PostgreSQL Version Matrix

| Version | Status | Support Until | Recommendation |
|---------|--------|---------------|----------------|
| 17 | Current LTS | Nov 2029 | **Recommended** |
| 16 | LTS | Nov 2028 | Safe choice |
| 15 | LTS | Nov 2027 | Acceptable |
| 14 | LTS | Nov 2026 | Consider upgrade |
| 18+ | Bleeding Edge | N/A | **Avoid in CI** |

### PostgreSQL with Extensions

```yaml
services:
  postgres:
    image: postgres:17
    env:
      POSTGRES_USER: postgres
      POSTGRES_PASSWORD: postgres
      POSTGRES_DB: test_db
    options: >-
      --health-cmd "pg_isready -U postgres"
      --health-interval 10s
      --health-timeout 5s
      --health-retries 5

steps:
  - name: Install PostgreSQL extensions
    run: |
      PGPASSWORD=postgres psql -h localhost -U postgres -d test_db -c "
        CREATE EXTENSION IF NOT EXISTS hstore;
        CREATE EXTENSION IF NOT EXISTS pgcrypto;
        CREATE EXTENSION IF NOT EXISTS pg_trgm;
      "
```

### PostgreSQL with pgvector

```yaml
services:
  postgres:
    image: pgvector/pgvector:pg17
    env:
      POSTGRES_USER: postgres
      POSTGRES_PASSWORD: postgres
      POSTGRES_DB: test_db
    options: >-
      --health-cmd "pg_isready -U postgres"
      --health-interval 10s
      --health-timeout 5s
      --health-retries 5

steps:
  - name: Enable pgvector
    run: |
      PGPASSWORD=postgres psql -h localhost -U postgres -d test_db -c "
        CREATE EXTENSION IF NOT EXISTS vector;
      "
```

## Redis

### Recommended Configuration

```yaml
services:
  redis:
    image: redis:7-alpine
    ports:
      - 6379:6379
    options: >-
      --health-cmd "redis-cli ping"
      --health-interval 10s
      --health-timeout 5s
      --health-retries 5
```

### Redis with Password

```yaml
services:
  redis:
    image: redis:7-alpine
    ports:
      - 6379:6379
    options: >-
      --health-cmd "redis-cli -a testpassword ping"
      --health-interval 10s
      --health-timeout 5s
      --health-retries 5
    env:
      REDIS_ARGS: "--requirepass testpassword"
```

## MySQL

### Recommended Configuration

```yaml
services:
  mysql:
    image: mysql:8.0
    env:
      MYSQL_ROOT_PASSWORD: root
      MYSQL_DATABASE: test_db
      MYSQL_USER: test
      MYSQL_PASSWORD: test
    ports:
      - 3306:3306
    options: >-
      --health-cmd "mysqladmin ping -h localhost -u root -proot"
      --health-interval 10s
      --health-timeout 5s
      --health-retries 10
```

## MongoDB

### Recommended Configuration

```yaml
services:
  mongodb:
    image: mongo:7
    env:
      MONGO_INITDB_ROOT_USERNAME: root
      MONGO_INITDB_ROOT_PASSWORD: root
      MONGO_INITDB_DATABASE: test_db
    ports:
      - 27017:27017
    options: >-
      --health-cmd "mongosh --eval 'db.runCommand(\"ping\").ok' --quiet"
      --health-interval 10s
      --health-timeout 5s
      --health-retries 5
```

## Elasticsearch

### Recommended Configuration

```yaml
services:
  elasticsearch:
    image: docker.elastic.co/elasticsearch/elasticsearch:8.11.0
    env:
      discovery.type: single-node
      ES_JAVA_OPTS: "-Xms512m -Xmx512m"
      xpack.security.enabled: "false"
    ports:
      - 9200:9200
    options: >-
      --health-cmd "curl -s http://localhost:9200/_cluster/health | grep -q '\"status\":\"green\\|yellow\"'"
      --health-interval 10s
      --health-timeout 10s
      --health-retries 10
```

## RabbitMQ

### Recommended Configuration

```yaml
services:
  rabbitmq:
    image: rabbitmq:3-management-alpine
    env:
      RABBITMQ_DEFAULT_USER: guest
      RABBITMQ_DEFAULT_PASS: guest
    ports:
      - 5672:5672
      - 15672:15672
    options: >-
      --health-cmd "rabbitmq-diagnostics -q ping"
      --health-interval 10s
      --health-timeout 5s
      --health-retries 5
```

## Troubleshooting

### Common Issues

| Issue | Cause | Solution |
|-------|-------|----------|
| `role "root" does not exist` | Missing user in health check | Add `-U postgres` to pg_isready |
| `connection refused` | Container not ready | Add/verify health check |
| `PGDATA already initialized` | Version mismatch | Use consistent version, clear volumes |
| `Out of memory` | Insufficient resources | Add `--shm-size=256mb` |
| `Too many connections` | Connection leak | Add connection pooling |

### Debugging Container Startup

```yaml
steps:
  - name: Debug service container
    run: |
      echo "=== PostgreSQL logs ==="
      docker logs $(docker ps -q --filter "ancestor=postgres:17") 2>&1 || true

      echo "=== Container status ==="
      docker ps -a

      echo "=== Network info ==="
      docker network ls
```

### Wait for Service Readiness

```yaml
steps:
  - name: Wait for PostgreSQL
    run: |
      for i in {1..30}; do
        if pg_isready -h localhost -U postgres; then
          echo "PostgreSQL is ready!"
          break
        fi
        echo "Waiting for PostgreSQL... ($i/30)"
        sleep 1
      done
```

## Performance Optimization

### PostgreSQL Test Performance

```yaml
services:
  postgres:
    image: postgres:17
    env:
      POSTGRES_USER: postgres
      POSTGRES_PASSWORD: postgres
      POSTGRES_DB: test_db
    options: >-
      --health-cmd "pg_isready -U postgres"
      --health-interval 10s
      --health-timeout 5s
      --health-retries 5
      --shm-size=256mb
    # Performance tuning for tests
    command: >-
      postgres
      -c shared_buffers=256MB
      -c fsync=off
      -c synchronous_commit=off
      -c full_page_writes=off
      -c max_connections=200
```

### Parallel Test Databases

```yaml
services:
  postgres:
    image: postgres:17
    env:
      POSTGRES_USER: postgres
      POSTGRES_PASSWORD: postgres
      POSTGRES_DB: test_db
    options: >-
      --health-cmd "pg_isready -U postgres"
      --health-interval 10s
      --health-timeout 5s
      --health-retries 5

steps:
  - name: Create parallel test databases
    run: |
      for i in {1..4}; do
        PGPASSWORD=postgres psql -h localhost -U postgres -c "CREATE DATABASE test_db_$i;"
      done
```

## Related Skills

| Skill | Relationship |
|-------|--------------|
| ci-cd | CI/CD pipeline configuration |
| postgresql | PostgreSQL development patterns |
| run-tests | Test infrastructure setup |

**Family:** code-quality (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: APPROVAL_REQUIRED

Summary:
- CI/CD infrastructure changes require review (APPROVAL_REQUIRED)
