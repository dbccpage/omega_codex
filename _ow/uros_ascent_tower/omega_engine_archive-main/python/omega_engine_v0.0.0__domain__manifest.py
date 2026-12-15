"""
--- yaml
title: manifest
file_name: manifest.py
file_location: ~/anomalon/anomalon_kernel/domain/manifest.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
The Anomalon Manifest
Registry of all Agents and Skills.
"""

from typing import Dict

# Import all Aspects
from anomalon_kernel.domain.agents.aiml_dev import ASPECT as AIML_DEV_AGENT
from anomalon_kernel.domain.agents.akrites import ASPECT as AKRITES_AGENT
from anomalon_kernel.domain.agents.aletheia import ASPECT as ALETHEIA_AGENT
from anomalon_kernel.domain.agents.are import ASPECT as ARE_AGENT
from anomalon_kernel.domain.agents.autoskill import ASPECT as AUTOSKILL_AGENT
from anomalon_kernel.domain.agents.blackrod import ASPECT as BLACKROD_AGENT
from anomalon_kernel.domain.agents.build_error_resolver import ASPECT as BUILD_ERROR_RESOLVER_AGENT
from anomalon_kernel.domain.agents.build_validator import ASPECT as BUILD_VALIDATOR_AGENT
from anomalon_kernel.domain.agents.career_team import ASPECT as CAREER_TEAM_AGENT
from anomalon_kernel.domain.agents.cartographer import ASPECT as CARTOGRAPHER_AGENT
from anomalon_kernel.domain.agents.cc_chair import ASPECT as CC_CHAIR_AGENT
from anomalon_kernel.domain.agents.code_review import ASPECT as CODE_REVIEW_AGENT
from anomalon_kernel.domain.agents.database_dev import ASPECT as DATABASE_DEV_AGENT
from anomalon_kernel.domain.agents.database_reviewer import ASPECT as DATABASE_REVIEWER_AGENT
from anomalon_kernel.domain.agents.database_sme import ASPECT as DATABASE_SME_AGENT
from anomalon_kernel.domain.agents.debug import ASPECT as DEBUG_AGENT
from anomalon_kernel.domain.agents.developers import ASPECT as DEVELOPERS_AGENT
from anomalon_kernel.domain.agents.devops import ASPECT as DEVOPS_AGENT
from anomalon_kernel.domain.agents.dianoia import ASPECT as DIANOIA_AGENT
from anomalon_kernel.domain.agents.documentation import ASPECT as DOCUMENTATION_AGENT
from anomalon_kernel.domain.agents.e2e_runner import ASPECT as E2E_RUNNER_AGENT
from anomalon_kernel.domain.agents.erc import ASPECT as ERC_AGENT
from anomalon_kernel.domain.agents.ergon import ASPECT as ERGON_AGENT
from anomalon_kernel.domain.agents.fastapi import ASPECT as FASTAPI_AGENT
from anomalon_kernel.domain.agents.github_mgr import ASPECT as GITHUB_MGR_AGENT
from anomalon_kernel.domain.agents.glossa import ASPECT as GLOSSA_AGENT
from anomalon_kernel.domain.agents.jester import ASPECT as JESTER_AGENT
from anomalon_kernel.domain.agents.kybernesis import ASPECT as KYBERNESIS_AGENT
from anomalon_kernel.domain.agents.lesson_planner import ASPECT as LESSON_PLANNER_AGENT
from anomalon_kernel.domain.agents.linter import ASPECT as LINTER_AGENT
from anomalon_kernel.domain.agents.market_intelligence import ASPECT as MARKET_INTELLIGENCE_AGENT
from anomalon_kernel.domain.agents.monkey import ASPECT as MONKEY_AGENT
from anomalon_kernel.domain.agents.normalization_auditor import ASPECT as NORMALIZATION_AUDITOR_AGENT
from anomalon_kernel.domain.agents.orchestrator import ASPECT as ORCHESTRATOR_AGENT
from anomalon_kernel.domain.agents.panepistimion import ASPECT as PANEPISTIMION_AGENT
from anomalon_kernel.domain.agents.pedagogy import ASPECT as PEDAGOGY_AGENT
from anomalon_kernel.domain.agents.phylax import ASPECT as PHYLAX_AGENT
from anomalon_kernel.domain.agents.planner import ASPECT as PLANNER_AGENT
from anomalon_kernel.domain.agents.postgresql import ASPECT as POSTGRESQL_AGENT
from anomalon_kernel.domain.agents.procurator_aeg import ASPECT as PROCURATOR_AEG_AGENT
from anomalon_kernel.domain.agents.procurator_alth import ASPECT as PROCURATOR_ALTH_AGENT
from anomalon_kernel.domain.agents.procurator_anl import ASPECT as PROCURATOR_ANL_AGENT
from anomalon_kernel.domain.agents.procurator_chr import ASPECT as PROCURATOR_CHR_AGENT
from anomalon_kernel.domain.agents.procurator_did import ASPECT as PROCURATOR_DID_AGENT
from anomalon_kernel.domain.agents.procurator_dkm import ASPECT as PROCURATOR_DKM_AGENT
from anomalon_kernel.domain.agents.procurator_eco import ASPECT as PROCURATOR_ECO_AGENT
from anomalon_kernel.domain.agents.procurator_eik import ASPECT as PROCURATOR_EIK_AGENT
from anomalon_kernel.domain.agents.procurator_epk import ASPECT as PROCURATOR_EPK_AGENT
from anomalon_kernel.domain.agents.procurator_exe import ASPECT as PROCURATOR_EXE_AGENT
from anomalon_kernel.domain.agents.procurator_hml import ASPECT as PROCURATOR_HML_AGENT
from anomalon_kernel.domain.agents.procurator_hrm import ASPECT as PROCURATOR_HRM_AGENT
from anomalon_kernel.domain.agents.procurator_kan import ASPECT as PROCURATOR_KAN_AGENT
from anomalon_kernel.domain.agents.procurator_kin import ASPECT as PROCURATOR_KIN_AGENT
from anomalon_kernel.domain.agents.procurator_krt import ASPECT as PROCURATOR_KRT_AGENT
from anomalon_kernel.domain.agents.procurator_man import ASPECT as PROCURATOR_MAN_AGENT
from anomalon_kernel.domain.agents.procurator_mer import ASPECT as PROCURATOR_MER_AGENT
from anomalon_kernel.domain.agents.procurator_mnm import ASPECT as PROCURATOR_MNM_AGENT
from anomalon_kernel.domain.agents.procurator_mor import ASPECT as PROCURATOR_MOR_AGENT
from anomalon_kernel.domain.agents.procurator_mtr import ASPECT as PROCURATOR_MTR_AGENT
from anomalon_kernel.domain.agents.procurator_myt import ASPECT as PROCURATOR_MYT_AGENT
from anomalon_kernel.domain.agents.procurator_nms import ASPECT as PROCURATOR_NMS_AGENT
from anomalon_kernel.domain.agents.procurator_pha import ASPECT as PROCURATOR_PHA_AGENT
from anomalon_kernel.domain.agents.procurator_phb import ASPECT as PROCURATOR_PHB_AGENT
from anomalon_kernel.domain.agents.procurator_phn import ASPECT as PROCURATOR_PHN_AGENT
from anomalon_kernel.domain.agents.procurator_prx import ASPECT as PROCURATOR_PRX_AGENT
from anomalon_kernel.domain.agents.procurator_sadc import ASPECT as PROCURATOR_SADC_AGENT
from anomalon_kernel.domain.agents.procurator_sch import ASPECT as PROCURATOR_SCH_AGENT
from anomalon_kernel.domain.agents.procurator_ska import ASPECT as PROCURATOR_SKA_AGENT
from anomalon_kernel.domain.agents.procurator_syn import ASPECT as PROCURATOR_SYN_AGENT
from anomalon_kernel.domain.agents.procurator_tch import ASPECT as PROCURATOR_TCH_AGENT
from anomalon_kernel.domain.agents.procurator_tim import ASPECT as PROCURATOR_TIM_AGENT
from anomalon_kernel.domain.agents.procurator_uc import ASPECT as PROCURATOR_UC_AGENT
from anomalon_kernel.domain.agents.procurator_zet import ASPECT as PROCURATOR_ZET_AGENT
from anomalon_kernel.domain.agents.product_owner import ASPECT as PRODUCT_OWNER_AGENT
from anomalon_kernel.domain.agents.python_reviewer import ASPECT as PYTHON_REVIEWER_AGENT
from anomalon_kernel.domain.agents.react import ASPECT as REACT_AGENT
from anomalon_kernel.domain.agents.refactor import ASPECT as REFACTOR_AGENT
from anomalon_kernel.domain.agents.releases import ASPECT as RELEASES_AGENT
from anomalon_kernel.domain.agents.router import ASPECT as ROUTER_AGENT
from anomalon_kernel.domain.agents.scrum import ASPECT as SCRUM_AGENT
from anomalon_kernel.domain.agents.security_scanner import ASPECT as SECURITY_SCANNER_AGENT
from anomalon_kernel.domain.agents.sentinel import ASPECT as SENTINEL_AGENT
from anomalon_kernel.domain.agents.social_media_specialist import ASPECT as SOCIAL_MEDIA_SPECIALIST_AGENT
from anomalon_kernel.domain.agents.sprint_architect import ASPECT as SPRINT_ARCHITECT_AGENT
from anomalon_kernel.domain.agents.student import ASPECT as STUDENT_AGENT
from anomalon_kernel.domain.agents.test_runner import ASPECT as TEST_RUNNER_AGENT
from anomalon_kernel.domain.agents.thanatos import ASPECT as THANATOS_AGENT
from anomalon_kernel.domain.agents.video_producer import ASPECT as VIDEO_PRODUCER_AGENT
from anomalon_kernel.domain.agents.wordpress import ASPECT as WORDPRESS_AGENT
from anomalon_kernel.domain.agents.wp_administrator import ASPECT as WP_ADMINISTRATOR_AGENT
from anomalon_kernel.domain.agents.wp_editor import ASPECT as WP_EDITOR_AGENT
from anomalon_kernel.domain.agents.wp_publisher import ASPECT as WP_PUBLISHER_AGENT
from anomalon_kernel.domain.agents.writer_agent import ASPECT as WRITER_AGENT_AGENT
from anomalon_kernel.domain.skills.autoskill import ASPECT as AUTOSKILL_SKILL
from anomalon_kernel.domain.skills.github import ASPECT as GITHUB_SKILL
from anomalon_kernel.domain.skills.math_analysis import ASPECT as MATH_ANALYSIS_SKILL
from anomalon_kernel.domain.skills.math_probability import ASPECT as MATH_PROBABILITY_SKILL
from anomalon_kernel.domain.skills.mathjax_rendering import ASPECT as MATHJAX_RENDERING_SKILL
from anomalon_kernel.domain.skills.skill_loader import ASPECT as SKILL_LOADER_SKILL
from anomalon_kernel.domain.types.sovereign_types import Aspect


class AspectFactory:
    _registry: Dict[str, Aspect] = {
        AIML_DEV_AGENT.name: AIML_DEV_AGENT,
        AKRITES_AGENT.name: AKRITES_AGENT,
        ALETHEIA_AGENT.name: ALETHEIA_AGENT,
        ARE_AGENT.name: ARE_AGENT,
        ARE_AGENT.name: ARE_AGENT,
        AUTOSKILL_AGENT.name: AUTOSKILL_AGENT,
        BLACKROD_AGENT.name: BLACKROD_AGENT,
        BUILD_ERROR_RESOLVER_AGENT.name: BUILD_ERROR_RESOLVER_AGENT,
        BUILD_VALIDATOR_AGENT.name: BUILD_VALIDATOR_AGENT,
        CAREER_TEAM_AGENT.name: CAREER_TEAM_AGENT,
        CARTOGRAPHER_AGENT.name: CARTOGRAPHER_AGENT,
        CC_CHAIR_AGENT.name: CC_CHAIR_AGENT,
        CODE_REVIEW_AGENT.name: CODE_REVIEW_AGENT,
        DATABASE_DEV_AGENT.name: DATABASE_DEV_AGENT,
        DATABASE_REVIEWER_AGENT.name: DATABASE_REVIEWER_AGENT,
        DATABASE_SME_AGENT.name: DATABASE_SME_AGENT,
        DEBUG_AGENT.name: DEBUG_AGENT,
        DEVELOPERS_AGENT.name: DEVELOPERS_AGENT,
        DEVOPS_AGENT.name: DEVOPS_AGENT,
        DIANOIA_AGENT.name: DIANOIA_AGENT,
        DOCUMENTATION_AGENT.name: DOCUMENTATION_AGENT,
        E2E_RUNNER_AGENT.name: E2E_RUNNER_AGENT,
        ERC_AGENT.name: ERC_AGENT,
        ERGON_AGENT.name: ERGON_AGENT,
        FASTAPI_AGENT.name: FASTAPI_AGENT,
        GITHUB_MGR_AGENT.name: GITHUB_MGR_AGENT,
        GLOSSA_AGENT.name: GLOSSA_AGENT,
        JESTER_AGENT.name: JESTER_AGENT,
        KYBERNESIS_AGENT.name: KYBERNESIS_AGENT,
        LESSON_PLANNER_AGENT.name: LESSON_PLANNER_AGENT,
        LINTER_AGENT.name: LINTER_AGENT,
        MARKET_INTELLIGENCE_AGENT.name: MARKET_INTELLIGENCE_AGENT,
        MONKEY_AGENT.name: MONKEY_AGENT,
        NORMALIZATION_AUDITOR_AGENT.name: NORMALIZATION_AUDITOR_AGENT,
        ORCHESTRATOR_AGENT.name: ORCHESTRATOR_AGENT,
        PANEPISTIMION_AGENT.name: PANEPISTIMION_AGENT,
        PEDAGOGY_AGENT.name: PEDAGOGY_AGENT,
        PHYLAX_AGENT.name: PHYLAX_AGENT,
        PLANNER_AGENT.name: PLANNER_AGENT,
        POSTGRESQL_AGENT.name: POSTGRESQL_AGENT,
        PROCURATOR_AEG_AGENT.name: PROCURATOR_AEG_AGENT,
        PROCURATOR_ALTH_AGENT.name: PROCURATOR_ALTH_AGENT,
        PROCURATOR_ANL_AGENT.name: PROCURATOR_ANL_AGENT,
        PROCURATOR_CHR_AGENT.name: PROCURATOR_CHR_AGENT,
        PROCURATOR_DID_AGENT.name: PROCURATOR_DID_AGENT,
        PROCURATOR_DKM_AGENT.name: PROCURATOR_DKM_AGENT,
        PROCURATOR_ECO_AGENT.name: PROCURATOR_ECO_AGENT,
        PROCURATOR_EIK_AGENT.name: PROCURATOR_EIK_AGENT,
        PROCURATOR_EPK_AGENT.name: PROCURATOR_EPK_AGENT,
        PROCURATOR_EXE_AGENT.name: PROCURATOR_EXE_AGENT,
        PROCURATOR_HML_AGENT.name: PROCURATOR_HML_AGENT,
        PROCURATOR_HRM_AGENT.name: PROCURATOR_HRM_AGENT,
        PROCURATOR_KAN_AGENT.name: PROCURATOR_KAN_AGENT,
        PROCURATOR_KIN_AGENT.name: PROCURATOR_KIN_AGENT,
        PROCURATOR_KRT_AGENT.name: PROCURATOR_KRT_AGENT,
        PROCURATOR_MAN_AGENT.name: PROCURATOR_MAN_AGENT,
        PROCURATOR_MER_AGENT.name: PROCURATOR_MER_AGENT,
        PROCURATOR_MNM_AGENT.name: PROCURATOR_MNM_AGENT,
        PROCURATOR_MOR_AGENT.name: PROCURATOR_MOR_AGENT,
        PROCURATOR_MTR_AGENT.name: PROCURATOR_MTR_AGENT,
        PROCURATOR_MYT_AGENT.name: PROCURATOR_MYT_AGENT,
        PROCURATOR_NMS_AGENT.name: PROCURATOR_NMS_AGENT,
        PROCURATOR_PHA_AGENT.name: PROCURATOR_PHA_AGENT,
        PROCURATOR_PHB_AGENT.name: PROCURATOR_PHB_AGENT,
        PROCURATOR_PHN_AGENT.name: PROCURATOR_PHN_AGENT,
        PROCURATOR_PRX_AGENT.name: PROCURATOR_PRX_AGENT,
        PROCURATOR_SADC_AGENT.name: PROCURATOR_SADC_AGENT,
        PROCURATOR_SCH_AGENT.name: PROCURATOR_SCH_AGENT,
        PROCURATOR_SKA_AGENT.name: PROCURATOR_SKA_AGENT,
        PROCURATOR_SYN_AGENT.name: PROCURATOR_SYN_AGENT,
        PROCURATOR_TCH_AGENT.name: PROCURATOR_TCH_AGENT,
        PROCURATOR_TIM_AGENT.name: PROCURATOR_TIM_AGENT,
        PROCURATOR_UC_AGENT.name: PROCURATOR_UC_AGENT,
        PROCURATOR_ZET_AGENT.name: PROCURATOR_ZET_AGENT,
        PRODUCT_OWNER_AGENT.name: PRODUCT_OWNER_AGENT,
        PYTHON_REVIEWER_AGENT.name: PYTHON_REVIEWER_AGENT,
        REACT_AGENT.name: REACT_AGENT,
        REFACTOR_AGENT.name: REFACTOR_AGENT,
        RELEASES_AGENT.name: RELEASES_AGENT,
        ROUTER_AGENT.name: ROUTER_AGENT,
        SCRUM_AGENT.name: SCRUM_AGENT,
        SECURITY_SCANNER_AGENT.name: SECURITY_SCANNER_AGENT,
        SENTINEL_AGENT.name: SENTINEL_AGENT,
        SOCIAL_MEDIA_SPECIALIST_AGENT.name: SOCIAL_MEDIA_SPECIALIST_AGENT,
        SPRINT_ARCHITECT_AGENT.name: SPRINT_ARCHITECT_AGENT,
        STUDENT_AGENT.name: STUDENT_AGENT,
        TEST_RUNNER_AGENT.name: TEST_RUNNER_AGENT,
        THANATOS_AGENT.name: THANATOS_AGENT,
        VIDEO_PRODUCER_AGENT.name: VIDEO_PRODUCER_AGENT,
        WORDPRESS_AGENT.name: WORDPRESS_AGENT,
        WP_ADMINISTRATOR_AGENT.name: WP_ADMINISTRATOR_AGENT,
        WP_EDITOR_AGENT.name: WP_EDITOR_AGENT,
        WP_PUBLISHER_AGENT.name: WP_PUBLISHER_AGENT,
        WRITER_AGENT_AGENT.name: WRITER_AGENT_AGENT,
        AUTOSKILL_SKILL.name: AUTOSKILL_SKILL,
        GITHUB_SKILL.name: GITHUB_SKILL,
        MATH_ANALYSIS_SKILL.name: MATH_ANALYSIS_SKILL,
        MATH_PROBABILITY_SKILL.name: MATH_PROBABILITY_SKILL,
        MATHJAX_RENDERING_SKILL.name: MATHJAX_RENDERING_SKILL,
        SKILL_LOADER_SKILL.name: SKILL_LOADER_SKILL,
    }

    @classmethod
    def get(cls, name: str) -> Aspect:
        return cls._registry[name]
