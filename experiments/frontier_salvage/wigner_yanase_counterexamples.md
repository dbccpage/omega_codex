# Wigner–Yanase counterexamples

Source: `omega_mathematical_atlas_20260808/quantum_dependency_atlas.md`, section "Wigner-Yanase: counterexamples before covariance". The recorded channel values are in `qam_wigner_yanase_fail_conditions.yaml` in this folder. Copied 2026-12-06.

`fm/lean/Tfqm/WorldCovariantWignerYanase.lean` proves one scoped decrease. It does not record these refutations. The covariance claim stays open.

For a density matrix and observable \(H\), the packet evaluates

\[
I_\rho(H)=-\frac12\operatorname{Tr}([\sqrt\rho,H]^2).
\]

- Universal CPTP monotonicity is `REFUTED`. The packet records an amplitude damping example with \(I_{\rm before}=0.040000\) and \(I_{\rm after}=0.108164\). Fail condition `QAM-WY-FC5`: amplitude damping \(\gamma=0.25\), \(\rho=(I-0.8X-0.6Y)/2\), \(H=X+Y\).
- Unital CPTP monotonicity is `REFUTED`. A Hadamard unitary sends the recorded example from \(0\) to \(1\). Fail condition `QAM-WY-FC7`: \(\rho=|0\rangle\langle 0|\), \(H=Z\). The packet also records 198/400 violations over random states.
- The covariant target is `OPEN`. The defensible same-generator target is

\[
\Phi(U_t\rho U_t^\dagger)=U_t\Phi(\rho)U_t^\dagger
\quad\Longrightarrow\quad
I_{\Phi(\rho)}(H)\le I_\rho(H),
\qquad U_t=e^{-itH}.
\]

The original pytest imported `universe_anomalonica.qam`. That module is not in this tree, and the atlas receipt already records `COLLECTION_FAIL_STALE_IMPORT`. The packet readme that still states the unital claim was left on the dump. The fail-conditions file is the amended record.
