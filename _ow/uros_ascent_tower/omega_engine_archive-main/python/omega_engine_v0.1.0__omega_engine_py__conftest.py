from __future__ import annotations 

import pytest 

from omega_discrete_deformation_algebra .dda_dag_builder import build_dda_dag 
from omega_discrete_deformation_algebra .dda_trace_logger import TraceLogger 

_session_logger :TraceLogger |None =None 


def pytest_sessionstart (session :pytest .Session )->None :
    global _session_logger 
    _session_logger =TraceLogger (runner_id ="pytest_session")
    _session_logger .__enter__ ()


def pytest_runtest_logreport (report :pytest .TestReport )->None :
    global _session_logger 
    if report .when =="call"and _session_logger is not None :
        if report .passed :
            _session_logger .record_step (
            letter ="E",
            action_name =f"test_pass:{report .nodeid }",
            input_state ="TEST_RUNNING",
            output_state ="TEST_PASSED",
            witness =f"WIT_PASS_{report .nodeid }",
            )
        elif report .failed :
            _session_logger .record_step (
            letter ="M",
            action_name =f"test_fail:{report .nodeid }",
            input_state ="TEST_RUNNING",
            output_state ="TEST_FAILED",
            witness =f"WIT_FAIL_{report .nodeid }",
            refusal_reason =str (report .longrepr )[:200 ],
            )


def pytest_sessionfinish (session :pytest .Session ,exitstatus :int )->None :
    global _session_logger 
    if _session_logger is not None :
        _session_logger .__exit__ (None ,None ,None )
        build_dda_dag (_session_logger .trace_dir )
        _session_logger =None 
