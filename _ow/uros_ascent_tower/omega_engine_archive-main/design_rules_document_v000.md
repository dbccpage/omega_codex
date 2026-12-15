--- yaml
title: design_rules_document_v000
file_name: design_rules_document_v000.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/.000/design_rules_document_v000.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

CHECKLIST
---

## CODES
[ [DONE], [WIP],[PLANNING],[NOT STARTED] ]

## PLANS
1. [DONE]: This is no longer used in our codebase: C:\Users\a343o\source\repos\anomalon\anomalon_kernel\.events
	a. Instead, we use "C:\Users\a343o\source\repos\anomalon\anomalon_kernel\.intelligence\.knowledge\.events"

2. [DONE]: This path "C:\Users\a343o\source\repos\anomalon\anomalon_kernel\.intelligence\prompt_fitness.jsonl"
	becomes "C:\Users\a343o\source\repos\anomalon\anomalon_kernel\.intelligence\.knowledge\prompt_fitness.jsonl"
	
3. [DONE]: This path C:\Users\a343o\source\repos\anomalon\anomalon_kernel\.intelligence (for all existing JSON-L) 
	becomes this path and this path ONLY!!!: "C:\Users\a343o\source\repos\anomalon\anomalon_kernel\.intelligence\.knowledge\"
	
4. [DONE]: All new knowledge coming from a source, EXTERNAL, to our anomalon_kernal, will be placed in this directory: 
		C:\Users\a343o\source\repos\anomalon\anomalon_kernel\.cognition\.external_knowledge_raw_data_source\
   a. This is the "Universal Knowledge Source Library" and its JSON-L files it will create will live individually here:
		C:\Users\a343o\source\repos\anomalon\anomalon_kernel\.intelligence\.knowledge\.external_knowledge
   b. All JSON-L in anomalon_kernel\.intelligence\.knowledge\.external_knowledge\
	 will be combined into individual JSON-L files living here "C:\Users\a343o\source\repos\anomalon\anomalon_kernel\.intelligence\.knowledge\.universal_basis\"
	 
5. [DONE]: We will use the directory C:\Users\a343o\source\repos\anomalon\anomalon_kernel\.cognition\.internal_kernel_knowledge_raw_data_source\
	for all misc files-of-record generated from inside the Anomalon Kernel.

	a. This data will be added to a single JSON-L universal_anonalon_kernel_basis.jsonl

6. [DONE]: All transcripts created in the Omega Engine between Monkey, Jester, Sentinel, Cartographer will be placed here and only here: C:\Users\a343o\source\repos\anomalon\anomalon_kernel\.vault\.forge_transcripts

7. [DONE]: All transcripts created in the Anomalon Kernel by Woland's Retinue will be placed here and only here: C:\Users\a343o\source\repos\anomalon\anomalon_kernel\.vault\.forge_transcripts

8. [DONE]: All transcripts created in the Anomalon Kernel by the prompt "Curator" will be placed here and only here: C:\Users\a343o\source\repos\anomalon\anomalon_kernel\.vault\.forge_transcripts

9. Whatever process is putting hardened_lambdas here: "C:\Users\a343o\source\repos\anomalon\.intelligence\hardened_lambdas.jsonl"
	I must stop putting them here and instead put them here "C:\Users\a343o\source\repos\anomalon\.intelligence\.knowledge\.hardened_lambdas\hardened_lambdas.jsonl"

10. Promoted prompts will NO LONGER go here: C:\Users\a343o\source\repos\anomalon\anomalon_kernel\.intelligence\promoted
	Instead, they will live here: C:\Users\a343o\source\repos\anomalon\anomalon_kernel\.intelligence\.promoted_prompts

11. This file: "C:\Users\a343o\source\repos\anomalon\anomalon_kernel\.intelligence\lambda_registry.jsonl"
	will now live here: "C:\Users\a343o\source\repos\anomalon\.intelligence\.knowledge\.hardened_lambdas\"
	
12. This file: "C:\Users\a343o\source\repos\anomalon\anomalon_kernel\.intelligence\universal_basis.jsonl"
	will now live here: "C:\Users\a343o\source\repos\anomalon\anomalon_kernel\.intelligence\.knowledge\.universal_basis\"
	
13. These 3 files:
	1. curator_journal.jsonl
	2. hardened_prompt_cache.jsonl
	3. prompt_fitness.jsonl
	Will now live here: "C:\Users\a343o\source\repos\anomalon\anomalon_kernel\.intelligence\.knowledge\.promoted_prompts\.prompt_cache\"

14. [PLANNING]: Review all files in the "anomalon_kernal/domain" directory. Are these domain objects? If so should we consider improving them along the lines of DDD or at least more structured and consolidated types? 

15. [PLANNING]: Review all files in the "anomalon_kernal/application" directory. Is each of these an application layer object? If not, where does it belong? Can it be consolidated with other objects in other layers? Remember we are using clean architecture so we can't be calling between layers  

16. [PLANNING]: Review all files in the "anomalon_kernal/infrastructure" directory. Is each of these an application layer object? If not, where does it belong? Can it be consolidated with other objects in other layers? Remember we are using clean architecture so we can't be calling between layers  
			a. Is our logging adequate? 
			b. Is our configuration service adequate? 
			c. Is our database context adequate? 
			d. Do you agree with the repository model? If so, how do we make it more adequate? 
			e. Keep SQLAlchemy ORM or just forget it right now. It's an additional nuisance 
			f. Introduce dependency injection or not? 

17. [PLANNING]: