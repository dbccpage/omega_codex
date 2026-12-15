# Sprint 135 Plan: Math Test

Kernel test sprint: calculus (derivative, integral) and one electrodynamics problem. Used to run the full sprint operation via PowerShell and see what breaks.

## Stories

### STORY-135-001: Derivative via Product Rule (2 pts)

**As a** kernel executor  
**I want** to compute the derivative of f(x) = x^2 * sin(x) using the Product Rule  
**So that** we verify CODEX-1 structural reasoning on calculus.

### STORY-135-002: Integral via Integration by Parts (2 pts)

**As a** kernel executor  
**I want** to evaluate the integral of x * e^x dx using Integration by Parts  
**So that** we verify hypergraph node transition (u/dv selection) per CODEX-1.

### STORY-135-003: Rotating Dipole in Conducting Shell (8 pts)

**As a** kernel executor  
**I want** to solve for E and B inside a conducting spherical shell with a rotating dipole at the center, boundary currents, Poynting vector outside, and self-torque  
**So that** we stress-test the math pipeline on a non-trivial electrodynamics problem.

### REQUIRED activity
0. Summon the @Blackrod for the entirety of this whole sprint. He will watch everything and everybody this time only.
1. Prompt or prompts used by the Monkey, Jester, and/or Cartographer
	a. Place the prompts that you use in this folder: `.anomalon/sprints/135/2_artifacts/prompts/`
2. What did each of these characters do?
	1. Monkey – when you complete your tasks, write what you did here: `.anomalon/sprints/135/2_artifacts/monkey_135.md`
	2. Jester – when you complete your tasks, write what you did here: `.anomalon/sprints/135/2_artifacts/jester_135.md`
	3. Cartographer – when you complete your tasks, write what you did here: `.anomalon/sprints/135/2_artifacts/cartographer_135.md`
3. What other agents and skills were spawned and what did each of them do? @Blackrod, note agent, skill, activity here: `.anomalon/sprints/135/2_artifacts/blackrod_135.md`
4. What were the intermediate results at each Tier utilized in formulating the answer? @Blackrod, add Tier usage to your notes file as you did in the last step.
5. What is the final answer? @Blackrod, record the developer's final result and tell us his identity in the file you used in the last two steps.

### CONSTRAINTS
1. You must be spawned by the Anomalon Kernel (Agents MCP Server). Do not use Cursor and hallucinate your activity!
2. Your must use Tier 0 first.
3. You must use Tier 1 after Tier 0 if Tier o did not solve the problem.

