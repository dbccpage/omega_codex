from __future__ import annotations

"""Finite occurrence graph declarations; no execution or admission authority."""
import re
from dataclasses import dataclass, fields
from ..value_objects.identifier import OperationId
from .typed_workflow_support import _ID
from .typed_workflow_support import _DIGEST
from .workflow_shape_error import WorkflowShapeError
from .typed_workflow_support import _identifier
from .typed_workflow_support import _slot
from .typed_workflow_support import _collection
from ._exact_value import _ExactValue
from .workflow_node_v1 import WorkflowNodeV1
from .workflow_binding_v1 import WorkflowBindingV1
from .workflow_input_v1 import WorkflowInputV1
from .typed_workflow_v1 import TypedWorkflowV1
