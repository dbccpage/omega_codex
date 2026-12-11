"""WF1 entry point; shared runtime never selects another workflow."""

from omega_engine_pfp.workflows.workflow_runtime import WorkflowRuntime

from . import workflow

runtime = WorkflowRuntime(workflow)


def main(argv=None):
    return runtime.main(argv)
