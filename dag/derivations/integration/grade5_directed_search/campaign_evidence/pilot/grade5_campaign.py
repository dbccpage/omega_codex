"""Resolve the three imports used by the hash-pinned 05-C pilot scripts."""

import sys

from experiments import grade5_campaign as campaign
from experiments.grade5_campaign import packet, providers, state

# Keep the pilot on the same provider, state and lock implementations as the CLI.
sys.modules.update({
    "grade5_campaign": campaign,
    "grade5_campaign.packet": packet,
    "grade5_campaign.providers": providers,
    "grade5_campaign.state": state,
})
