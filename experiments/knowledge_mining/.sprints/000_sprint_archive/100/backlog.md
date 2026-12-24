# BACKLOG

## OBJECTIVES

### O1: Review Claude Code Agent: procurator-sadc and Claude Code Skill: procurator-sadc
1. Agent: procurator-sadc is already in production
2. Skill: procurator-sadc is already in production
3. These skills were added to Claude Code in PROD to be used by procurator-sadc:
	.claude/skills/architecture-governance/SKILL.md
	.claude/skills/delivery-health-audit/SKILL.md
	.claude/skills/ppandt-calibration/SKILL.md
	.claude/skills/exec-questions/SKILL.md
	.claude/skills/decision-log-and-followthrough/SKILL.md
4. We must consider this family of skills and common constraints we see in the agent and skills definitions.

### O2: World-model / observability layer that every meta-agent can “see”
1. See the two files here: C:\Users\a343o\source\repos\anomalon\sdlc\sprints\100\0_planning_documents\
2. What can we do to measure the current count of solo agents and skills that we can benefit by employing them in a close looping family?

### O3: Create Curious Council Procurator Agent and Skill inside Claude Code
1. The new agent file is here: "C:\Users\a343o\source\repos\anomalon\sdlc\agents\_archived\council-hierarchy\procurator-cc\procurator-cc.md"
	a. It includes the first-procurator-cc and second-procurator-cc.
	
2. The new Skill file is here: "C:\Users\a343o\source\repos\anomalon\.claude\skills\procurator-cc\SKILL.md"
3. Additional skills are needed by procurator-cc:
	- cc-chair (root council meeting engine)
		location: "C:\Users\a343o\source\repos\anomalon\.claude\skills\cc-chair\SKILL.md"
		**1**We must organize contraints and family membership if possible
		
	- anti-bullshit-audit (claims → evidence → uncertainty)
		location: "C:\Users\a343o\source\repos\anomalon\.claude\skills\anti-bullshit-audit\SKILL.md"
		**1**We must organize contraints and family membership if possible
	
	- consequence-design (incentives, commitments, feedback loops)
		location: "C:\Users\a343o\source\repos\anomalon\.claude\skills\consequence-design\SKILL.md"
		**1**We must organize contraints and family membership if possible	
	
	- triad-inquiry (question portfolio + experiments)
		location: "C:\Users\a343o\source\repos\anomalon\.claude\skills\triad-inquiry\SKILL.md"
		**1**We must organize contraints and family membership if possible
		
	- cross-council-symmetry (drift detection + alignment)
		location: "C:\Users\a343o\source\repos\anomalon\.claude\skills\cross-council-symmetry\SKILL.md"
		**1**We must organize contraints and family membership if possible
		
	- blackrod-followthrough (commitment tracking + verification)
		location: "C:\Users\a343o\source\repos\anomalon\.claude\skills\blackrod-followthrough\SKILL.md"
		**1**We must organize contraints and family membership if possible

### O4: Ensure that Claude Code's Two New Agents and Many Skills are reflected in Agents MCP SDLC
1. New Claude Code agents must also be placed here: C:\Users\a343o\source\repos\anomalon\sdlc\agents\agents\
2. All new Claude Code skills must be placed here: C:\Users\a343o\source\repos\anomalon\sdlc\skills\skills\

### O5: Eliminate
1. Remove this code from the file system and any reference to it in code unless a reviewer or architect objects: C:\Users\a343o\source\repos\anomalon\sdlc\agents\schemas\.
2. Delete thi folder and its contents: "C:\Users\a343o\source\repos\anomalon\sdlc\skills\_archived\duplicate-variants"
3. When ready, duplicate all Claude Code Skills and skills-related folders to this dir: C:\Users\a343o\source\repos\anomalon\sdlc\skills\skills
4. Now, both our skills files are identical in PROD.
5. When ready, duplicate all Claude Code Agent file and related folders to this dir: C:\Users\a343o\source\repos\anomalon\sdlc\agents\agents\.
6. Now, both our agents files are identical in PROD.