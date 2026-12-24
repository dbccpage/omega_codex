"import jax\nimport jax.numpy as jnp\nfrom jax import grad, hessian\nimport numpy as np\nimport random\nfrom typing import Callable, Tuple, Optional, List\n\ndef estimate_curvature_hessian(f: Callable, x: jnp.ndarray) -> jnp.ndarray:\n    return hessian(f)
<truncated 6892 bytes>

"import json\nimport numpy as np\nimport networkx as nx\nimport matplotlib.pyplot as plt\nfrom sklearn.decomposition import PCA\nfrom sklearn.manifold import TSNE\nfrom sklearn.ensemble import RandomForestClassifier\nfrom sklearn.model_selection import tra
<truncated 5526 bytes>

"import jax.numpy as jnp\nfrom curvatura_engine import CurvatureGuidedMCTS\nfrom curvatura_oracle import CurvaturaOracle\n\ndef multimodal_2d(x):\n    \"\"\"\n    A 2D multimodal function with sharp and flat minima.\n    Bounds: [-4, 4], global min should 
<truncated 1961 bytes>

