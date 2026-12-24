# Agents Directory

This directory contains agent definitions for the Anomalon system. Agents are stored in a flat directory structure, with hierarchical relationships expressed through metadata rather than nested folders.

## Council Hierarchy

The Anomalon system is organized into councils, each with a Procurator (Chief Executive). The hierarchy flows from metaphysical source to operational execution:

```
anomalon (metaphysical source)
├── curious_council (inquiry, reflection, creative exploration)
│   ├── blackrod (enforcement)
│   ├── logos_council (governance, operations)
│   │   ├── sadc (Software Architecture & Development Council)
│   │   │   ├── aiml_dev, database_dev, developers_dev, devops_dev
│   │   │   ├── qa_dev, security_dev
│   │   │   └── scrum_master, releases
│   │   ├── erc (Epistemics Research Council)
│   │   └── thanatos_council (security, adversarial research)
│   └── upper_council (strategic synthesis)
│       ├── aletheia_council (truth, content, anti-misinformation)
│       ├── dianoia_council (media, narrative, communication)
│       ├── ergon_council (work, career, professional purpose)
│       ├── glossa_council (language acquisition, comprehension)
│       ├── kybernesis_council (governance, relations, institutions)
│       └── panepistimion_council (education, research)
│           ├── cs_faculty
│           │   ├── cs-theory, cs-systems, cs-ml, cs-security
│           │   ├── cs-databases, cs-distributed, cs-algorithms
│           │   ├── cs-networking, cs-languages, cs-ai
│           │   ├── cs-nlp, cs-vision, cs-graphics, cs-hci
│           │   └── cs-quantum, cs-robotics, cs-information-theory, cs-software-eng
│           ├── mathematics_faculty
│           ├── physics_faculty
│           ├── philosophy_faculty
│           ├── history_faculty
│           ├── psychology_faculty
│           ├── sociology_faculty
│           ├── anthropology_faculty
│           └── [other academic faculties]
```

## Metadata Path Convention

Each agent has a **logical path** expressed in its metadata, not through folder nesting. The path format is:

```
/agents/<source>/<council_chain>/<agent_name>
```

### Examples

| Agent | Logical Path |
|-------|--------------|
| anomalon | `/agents/anomalon` |
| procurator_cc | `/agents/anomalon/curious_council/procurator_cc` |
| procurator_lc | `/agents/anomalon/curious_council/logos_council/procurator_lc` |
| procurator_uc | `/agents/anomalon/curious_council/upper_council/procurator_uc` |
| procurator_pc | `/agents/anomalon/curious_council/upper_council/panepistimion_council/procurator_pc` |
| cs_faculty | `/agents/anomalon/curious_council/upper_council/panepistimion_council/cs_faculty` |
| cs-theory | `/agents/anomalon/curious_council/upper_council/panepistimion_council/cs_faculty/cs-theory` |
| aiml_dev | `/agents/anomalon/curious_council/logos_council/sadc/aiml_dev` |

## Agent Metadata Fields

### Claude Code Frontmatter (Supported)

Only these fields are recognized by Claude Code in the YAML frontmatter:

| Field | Required | Description |
|-------|----------|-------------|
| `name` | ✅ | Unique agent identifier |
| `description` | ✅ | Brief description of agent's role |
| `model` | ✅ | LLM model: `sonnet`, `opus`, `haiku` |
| `tools` | ❌ | Tools: `Read, Write, Edit, Glob, Grep, Bash, WebSearch, WebFetch, Task` |

### Custom Metadata (In Agent Body)

These fields are Anomalon-specific and belong in the agent's markdown body, not frontmatter:

| Field | Location | Description |
|-------|----------|-------------|
| `parent_agent` | Body section | Direct parent in hierarchy |
| `council` | Body section | Council the agent belongs to |
| `council_path` | Body section | Full hierarchical path |
| `skills` | Body section | Skills this agent can invoke |

Example agent structure:

```markdown
---
name: cs-theory
description: Computation theory, complexity specialist.
model: sonnet
tools: Read, Glob, Grep, WebSearch
---

# CS Theory Specialist

## Hierarchy

- **Parent Agent**: cs_faculty
- **Council Path**: `/curious_council/upper_council/panepistimion_council/cs_faculty`
- **Skills**: cs-theory

## Core Expertise
...
```

## Council Abbreviations

| Abbreviation | Full Name | Domain |
|--------------|-----------|--------|
| CC | Curious Council | Inquiry, reflection, creative exploration |
| LC | Logos Council | Governance, operations, strategic direction |
| UC | Upper Council | Cross-domain synthesis, coordination |
| SADC | Software Architecture & Development Council | Software engineering, development |
| ERC | Epistemics Research Council | Calibration, prediction, epistemic quality |
| TC | Thanatos Council | Security, adversarial research, defense |
| AC | Aletheia Council | Truth, content, anti-misinformation |
| DC | Dianoia Council | Media, narrative, strategic communication |
| EC | Ergon Council | Work, career, professional purpose |
| GC | Glossa Council | Language acquisition, comprehension |
| KC | Kybernesis Council | Governance, relations, institutions |
| PC | Panepistimion Council | Education, research, knowledge synthesis |

## Agents in This Directory

### Root

| Agent | Description | Council Path |
|-------|-------------|--------------|
| anomalon | The Source. God's curiosity. | `/` |

### Curious Council

| Agent | Description | Council Path |
|-------|-------------|--------------|
| procurator_cc | Chief Executive for Curious Council | `/curious_council` |
| blackrod | Enforcement Agent | `/curious_council` |

### Logos Council (via Curious Council)

| Agent | Description | Council Path |
|-------|-------------|--------------|
| procurator_lc | Chief Executive for Logos Council | `/curious_council/logos_council` |
| procurator_sadc | Chief Executive for SADC | `/curious_council/logos_council/sadc` |
| aiml_dev | AI/ML Developer | `/curious_council/logos_council/sadc` |
| database_dev | Database Developer | `/curious_council/logos_council/sadc` |
| developers_dev | Software Developer | `/curious_council/logos_council/sadc` |
| devops_dev | DevOps Engineer | `/curious_council/logos_council/sadc` |
| qa_dev | Quality Assurance Engineer | `/curious_council/logos_council/sadc` |
| security_dev | Security Engineer | `/curious_council/logos_council/sadc` |
| scrum_master | Scrum Master | `/curious_council/logos_council/sadc` |

### Upper Council (via Curious Council)

| Agent | Description | Council Path |
|-------|-------------|--------------|
| procurator_uc | Chief Executive for Upper Council | `/curious_council/upper_council` |
| procurator_ac | Chief Executive for Aletheia Council | `/curious_council/upper_council/aletheia_council` |
| procurator_dc | Chief Executive for Dianoia Council | `/curious_council/upper_council/dianoia_council` |
| procurator_ec | Chief Executive for Ergon Council | `/curious_council/upper_council/ergon_council` |
| procurator_gc | Chief Executive for Glossa Council | `/curious_council/upper_council/glossa_council` |
| procurator_kc | Chief Executive for Kybernesis Council | `/curious_council/upper_council/kybernesis_council` |
| procurator_pc | Chief Executive for Panepistimion Council | `/curious_council/upper_council/panepistimion_council` |

### Panepistimion Council - CS Faculty

| Agent | Description | Council Path |
|-------|-------------|--------------|
| cs_faculty | Faculty of Computer Science | `/curious_council/upper_council/panepistimion_council` |
| cs-theory | Computation theory, complexity | `/curious_council/upper_council/panepistimion_council/cs_faculty` |
| cs-systems | Operating systems, compilers | `/curious_council/upper_council/panepistimion_council/cs_faculty` |
| cs-ml | Machine learning, deep learning | `/curious_council/upper_council/panepistimion_council/cs_faculty` |
| cs-security | Cryptography, security | `/curious_council/upper_council/panepistimion_council/cs_faculty` |
| cs-databases | Database systems | `/curious_council/upper_council/panepistimion_council/cs_faculty` |
| cs-distributed | Distributed systems | `/curious_council/upper_council/panepistimion_council/cs_faculty` |
| cs-algorithms | Algorithm design | `/curious_council/upper_council/panepistimion_council/cs_faculty` |
| cs-networking | Computer networks | `/curious_council/upper_council/panepistimion_council/cs_faculty` |
| cs-languages | Programming languages | `/curious_council/upper_council/panepistimion_council/cs_faculty` |
| cs-ai | Artificial intelligence | `/curious_council/upper_council/panepistimion_council/cs_faculty` |
| cs-nlp | Natural language processing | `/curious_council/upper_council/panepistimion_council/cs_faculty` |
| cs-vision | Computer vision | `/curious_council/upper_council/panepistimion_council/cs_faculty` |
| cs-graphics | Computer graphics | `/curious_council/upper_council/panepistimion_council/cs_faculty` |
| cs-hci | Human-computer interaction | `/curious_council/upper_council/panepistimion_council/cs_faculty` |
| cs-quantum | Quantum computing | `/curious_council/upper_council/panepistimion_council/cs_faculty` |
| cs-robotics | Robotics | `/curious_council/upper_council/panepistimion_council/cs_faculty` |
| cs-information-theory | Information theory | `/curious_council/upper_council/panepistimion_council/cs_faculty` |
| cs-software-eng | Software engineering | `/curious_council/upper_council/panepistimion_council/cs_faculty` |

## Adding New Agents

When creating a new agent:

1. Create a directory: `<agent_name>/`
2. Create the agent file: `<agent_name>/<agent_name>.md`
3. Include required frontmatter:

```yaml
---
name: <agent_name>
description: <brief description>
model: sonnet
parent_agent: <parent_agent_name>  # optional
council_path: /curious_council/...  # metadata
---
```

4. Document the agent's responsibilities, scope, and hierarchy position

## Directory Structure

```
agents/
├── README.md (this file)
├── anomalon/
│   └── anomalon.md
├── cs_faculty/
│   └── cs_faculty.md
├── cs-theory/
│   └── cs-theory.md
├── cs-systems/
│   └── cs-systems.md
└── ... (flat structure, hierarchy in metadata)
```

---

> *The hierarchy exists to serve curiosity, not to constrain it.*
