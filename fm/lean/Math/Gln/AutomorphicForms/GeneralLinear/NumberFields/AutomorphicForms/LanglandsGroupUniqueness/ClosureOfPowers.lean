import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas

open Filter Topology Matrix Function
open GaussianFoundations.Lie (IsLie)
open ModelCorollaries.Statement (Rep)

namespace GeneralLinearForms.Unique
namespace StrongP
variable {G G' Γ : Cpt} {γ : G →ₜ* Γ} {γ' : G' →ₜ* Γ} {R : G → G' → Prop}

theorem conj_mem_procyclicCentralizerElements {τ : Γ} (h : τ ∈ ProcyclicCentralizerElements Γ) (σ : Γ) : σ * τ * σ⁻¹ ∈ ProcyclicCentralizerElements Γ := fun k y p c => by
  have := h k (σ⁻¹ * y * σ) p (by
    rw [conj_pow] at c
    have := c.map (MulAut.conj σ⁻¹)
    simpa [mul_assoc] using this)
  have m : Set.MapsTo (fun x => σ * x * σ⁻¹) (Subgroup.zpowers τ : Set Γ) (Subgroup.zpowers (σ * τ * σ⁻¹) : Set Γ) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, conj_zpow⟩
  simpa [mul_assoc] using m.closure (by fun_prop) this

theorem split {g y : G} (h : γ y ∈ closure (Subgroup.zpowers (γ g) : Set Γ)) : ∃ z ∈ componentMapKernel γ, ∃ c, Commute c g ∧ y = z * c := by
  have : closure (Subgroup.zpowers (γ g) : Set Γ) ⊆ γ '' {c | c * g = g * c} := closure_minimal (by
    rintro _ ⟨n, rfl⟩
    exact ⟨g ^ n, (Commute.refl g).zpow_left n, map_zpow γ g n⟩) ((isClosed_eq (by fun_prop) (by fun_prop)).isCompact.image γ.continuous).isClosed
  obtain ⟨c, a, e⟩ := this h
  exact ⟨y * c⁻¹, by simp [e], c, a, by simp⟩

theorem based_symm (h : Based γ γ' R) : Based γ' γ (flip R) := ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1.symm, fun g' g r => (h.2.2.2.2 g g' r).symm⟩

theorem s1_symm {g g'} (h : S1 γ γ' R g g') : S1 γ' γ (flip R) g' g :=
  Set.MapsTo.closure (f := Prod.swap) (s := {p | S0 γ γ' R p.1 p.2}) (t := {p | S0 γ' γ (flip R) p.1 p.2}) (fun p m => ⟨m.1, m.2.1.symm, show γ' p.2 ∈ _ from m.2.1 ▸ m.2.2⟩) continuous_swap h

theorem contAt {U : Subgroup Γ} (o : IsOpen (U : Set Γ)) {f} (h : IsCharacterOn₂ (pre γ U) f) {g} (m : γ g ∈ U) : ContinuousAt f g :=
  (continuousOn_iff_continuous_domRestrict.2 h.continuous).continuousAt ((o.preimage γ.continuous).mem_nhds m)

theorem sub (h6 : St_classes) (h : Based γ γ' R) (g g') (s : S1 γ γ' R g g') : R g g' :=
  closure_minimal (fun _ m => m.1) (h6 G G' R h.2.2.2.1).closed s

theorem side (h6 : St_classes) (h10 : St_const) (h12 : St_twin) (h : Based γ γ' R) : OneSidedClosedCorrespondence γ γ' (S1 γ γ' R) := by
  have m := h.2.2.2.1
  have same g g' (s : S1 γ γ' R g g') : γ g = γ' g' := closure_minimal (t := {p : G × G' | γ p.1 = γ' p.2}) (fun _ m => m.2.1) (isClosed_eq (by fun_prop) (by fun_prop)) s
  have total g : ∃ g', S1 γ γ' R g g' := by
    have d := h.1.dense.preimage (γ.toMonoidHom.isOpenMap_of_sigmaCompact h.2.1.1 γ.continuous)
    have : closure (γ ⁻¹' ProcyclicCentralizerElements Γ) ⊆ Prod.fst '' closure {p : G × G' | S0 γ γ' R p.1 p.2} := closure_minimal (fun x k => by
      obtain ⟨x', r, e⟩ := (h10 G G' Γ γ γ' R h).1 x
      exact ⟨(x, x'), subset_closure ⟨r, e, k⟩, rfl⟩) (isClosed_closure.isCompact.image continuous_fst).isClosed
    obtain ⟨p, a, rfl⟩ := this (d g)
    exact ⟨p.2, a⟩
  have conj g g' y y' (s : S1 γ γ' R g g') (e : γ y = γ' y') : S1 γ γ' R (y * g * y⁻¹) (y' * g' * y'⁻¹) :=
    Set.MapsTo.closure (f := fun p : G × G' => (y * p.1 * y⁻¹, y' * p.2 * y'⁻¹)) (t := {p | S0 γ γ' R p.1 p.2}) (fun p k => ⟨m.2.conj _ _ y' (m.1.conj _ _ y k.1), by simp [e, k.2.1], by
      simpa using conj_mem_procyclicCentralizerElements k.2.2 (γ y)⟩) (by fun_prop) s
  refine ⟨isClosed_closure, same, total, conj, fun g g' k s => ?_, fun U o f c => ?_⟩
  · refine Set.MapsTo.closure_left (f := fun p : G × G' => (p.1 ^ k, p.2 ^ k)) (fun p q => ?_) (by fun_prop) isClosed_closure s
    obtain ⟨x, t⟩ := total (p.1 ^ k)
    obtain ⟨y, rfl⟩ := isConj_iff.1 (((h6 G G' R m).classes _ _ _ _ (m.1.pow _ _ k q.1) (sub h6 h _ _ t)).1 (.refl _))
    rcases k.eq_zero_or_pos with rfl | p0
    · simpa [S1] using t
    have e := same _ _ t
    simp only [map_mul, map_pow, map_inv, ← q.2.1] at e
    have := q.2.2 k (γ' y) p0 (eq_mul_inv_iff_mul_eq.1 e).symm
    rw [q.2.1] at this
    obtain ⟨z, zk, c, cc, rfl⟩ := split this
    have := conj _ _ 1 z⁻¹ t (by rw [map_one, map_inv, mem_continuousHomKer_iff.1 zk, inv_one])
    rw [show z⁻¹ * (z * c * p.2 ^ k * (z * c)⁻¹) * z⁻¹⁻¹ = c * p.2 ^ k * c⁻¹ by group, (cc.pow_right k).eq, mul_inv_cancel_right, one_mul, inv_one, mul_one] at this
    exact this
  · obtain ⟨f', c', t⟩ := h12 G G' Γ γ γ' R h U o f c
    refine ⟨f', c', fun g g' s u => tendsto_nhds_unique_of_frequently_eq (l := 𝓝 (g, g')) ((contAt o c u).tendsto.comp (continuous_fst.tendsto _))
      ((contAt o c' (same _ _ s ▸ u)).tendsto.comp (continuous_snd.tendsto _)) ?_⟩
    exact ((mem_closure_iff_frequently.1 s).and_eventually ((o.preimage (γ.continuous.comp continuous_fst)).mem_nhds u)).mono fun p k => t _ _ k.1 k.2
end StrongP

theorem s_strong (h6 : St_classes) (h10 : St_const) (h12 : St_twin) : St_strong := fun G G' Γ γ γ' R h => by
  refine ⟨⟨h.2.1, h.2.2.1, StrongP.side h6 h10 h12 h, ?_⟩, StrongP.sub h6 h⟩
  rw [show flip (S1 γ γ' R) = S1 γ' γ (flip R) from funext fun _ => funext fun _ => propext ⟨StrongP.s1_symm, StrongP.s1_symm⟩]
  exact StrongP.side h6 h10 h12 (StrongP.based_symm h)

end GeneralLinearForms.Unique
