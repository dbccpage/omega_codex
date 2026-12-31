import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.WreathProductKernel

open Filter Topology Matrix MeasureTheory Function
open GaussianFoundations.Lie (IsLie)
open ModelCorollaries.Statement (Rep)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.ConstP
open GenericP

variable {G G' Γ : Cpt} {γ : G →ₜ* Γ} {γ' : G' →ₜ* Γ} {R : G → G' → Prop}

theorem based_symm (b : Based γ γ' R) : Based γ' γ (flip R) := ⟨b.1, b.2.2.1, b.2.1, ⟨b.2.2.2.1.2, b.2.2.2.1.1⟩, fun _ _ h => (b.2.2.2.2 _ _ h).symm⟩
theorem pair_symm {M M'} (p : Pair R M M') : Pair (flip R) M' M := ⟨p.2.1, p.1, p.2.2.2.1, p.2.2.1, fun _ _ h => (p.2.2.2.2 _ _ h).symm⟩
theorem s0_symm {g g'} (h : S0 γ γ' R g g') : S0 γ' γ (flip R) g' g := ⟨h.1, h.2.1.symm, h.2.1 ▸ h.2.2⟩

theorem partner (b : Based γ γ' R) (g) : ∃ g', R g g' ∧ γ g = γ' g' := by
  obtain ⟨g', h⟩ := b.2.2.2.1.1.total g
  obtain ⟨c, hc⟩ := isConj_iff.1 (b.2.2.2.2 _ _ h).symm
  obtain ⟨y, rfl⟩ := b.2.2.1.1 c
  exact ⟨y * g' * y⁻¹, b.2.2.2.1.2.conj _ _ y h, by rw [map_mul, map_mul, map_inv, hc]⟩

theorem image_le (b : Based γ γ' R) {M M'} (p : Pair R M M') : γ '' M ⊆ γ' '' M' := by
  rintro _ ⟨g, m, rfl⟩
  obtain ⟨g', h, e⟩ := partner b g
  exact ⟨g', (p.2.2.2.2 _ _ h).1 m, e.symm⟩

theorem pair_inf (b : Based γ γ' R) {M M'} (p : Pair R M M') {A : Subgroup Γ} (a : IsOpenNormal A) : Pair R (M ⊓ pre γ A) (M' ⊓ pre γ' A) := by
  obtain ⟨n, n', c, c', p⟩ := p
  have := a.1
  have k := A.isClosed_of_isOpen a.2
  refine ⟨inferInstance, inferInstance, c.inter (k.preimage γ.continuous), c'.inter (k.preimage γ'.continuous), fun g g' h => and_congr (p _ _ h) ?_⟩
  obtain ⟨y, hy⟩ := isConj_iff.1 (b.2.2.2.2 _ _ h)
  show γ g ∈ A ↔ γ' g' ∈ A
  rw [← hy]; exact ⟨fun h => this.conj_mem _ h y, fun h => by simpa [mul_assoc] using this.conj_mem' _ h y⟩

theorem exists_lone_of_mem_Om [TotallyDisconnectedSpace Γ] {τ : Γ} (h : τ ∈ ProcyclicCentralizerElements Γ) {V : Subgroup Γ} (v : IsOpenNormal V) : ∃ B, IsOpenNormal B ∧ CommutatorMemImpZpowersSup V B 1 τ := by
  have o : IsOpen (Subgroup.zpowers τ ⊔ V : Subgroup Γ).carrier := Subgroup.isOpen_mono le_sup_right v.2
  have k := (o.isClosed_compl.isCompact.image (f := fun y => y * τ ^ 1 * y⁻¹ * (τ ^ 1)⁻¹) (by fun_prop)).isClosed
  obtain ⟨B, b, l⟩ := exists_on (k.isOpen_compl.mem_nhds (x := 1) fun ⟨y, n, e⟩ => n (closure_minimal (fun _ h => Subgroup.mem_sup_left h)
    (Subgroup.isClosed_of_isOpen _ o) (h 1 y one_pos (commutatorElement_eq_one_iff_commute.1 e))))
  exact ⟨B, b, fun y hy => by_contra fun n => l hy ⟨y, n, rfl⟩⟩

variable (γ') in
def Close (M' : Subgroup G') [M'.Normal] (g' h' : G') : Prop := ∃ y ∈ componentMapKernel γ', QuotientGroup.mk' M' (y * g' * y⁻¹) = QuotientGroup.mk' M' h'
theorem Close.symm {M' : Subgroup G'} [M'.Normal] {g' h'} (h : Close γ' M' g' h') : Close γ' M' h' g' := by
  obtain ⟨y, k, e⟩ := h
  exact ⟨y⁻¹, inv_mem k, by simp only [map_mul, map_inv, ← e]; group⟩
theorem Close.trans {M' : Subgroup G'} [M'.Normal] {g' h' k'} (h : Close γ' M' g' h') (h' : Close γ' M' h' k') : Close γ' M' g' k' := by
  obtain ⟨y, k, e⟩ := h
  obtain ⟨z, k', e'⟩ := h'
  exact ⟨z * y, mul_mem k' k, by simp only [map_mul, map_inv, ← e', ← e]; group⟩

theorem star (h5 : St_pair) (b : Based γ γ' R) {M M'} (p : Pair R M M') [M'.Normal] {A : Subgroup Γ} (a : IsOpenNormal A) {g g' h h'} (r : R g g') (e : γ g = γ' g')
    (r' : R h h') (e' : γ h = γ' h') (m : g⁻¹ * h ∈ M) (ma : (γ g)⁻¹ * γ h ∈ A) (l : CommutatorMemImpZpowersSup (M'.map γ'.toMonoidHom) A 1 (γ g)) : Close γ' M' g' h' := by
  obtain ⟨y, y1, y2⟩ := (h5 _ _ R b.2.2.2.1).2.2.2 _ _ _ _ _ _ (pair_inf b p a) r r' ⟨m, by simpa [mem_pre] using ma⟩
  have y2 : γ' ((y * g' * y⁻¹)⁻¹ * h') ∈ A := y2
  have := Subgroup.Normal.map ‹M'.Normal› γ'.toMonoidHom b.2.2.1.1
  have t := l (γ' y) (by
    have := a.1.conj_mem _ (mul_mem ma (inv_mem y2)) (γ g)
    simp only [map_mul, map_inv, ← e, ← e'] at this
    convert this using 1; group)
  rw [sup_comm] at t
  obtain ⟨_, ⟨u, um, rfl⟩, _, ⟨n, rfl⟩, t⟩ := Subgroup.mem_sup_of_normal_left.1 t
  have t : γ' u * γ g ^ n = γ' y := t
  refine ⟨u⁻¹ * y * g' ^ (-n), by rw [mem_continuousHomKer_iff, map_mul, map_mul, map_inv, map_zpow, ← t, e]; group, ?_⟩
  have u1 : QuotientGroup.mk' M' u = 1 := (QuotientGroup.eq_one_iff u).2 um
  rw [← show QuotientGroup.mk' M' _ = QuotientGroup.mk' M' h' from QuotientGroup.eq.2 y1]
  simp only [map_mul, map_inv, map_zpow, u1]; group

end ConstP
open ConstP GenericP
theorem s_const (h5 : St_pair) : St_const := by
  intro G G' Γ γ γ' R b
  refine ⟨partner b, fun M M' p => ?_⟩
  have im := (image_le b p).antisymm (image_le (based_symm b) (pair_symm p))
  refine ⟨im, fun o g g' h h' sg sh m => ?_⟩
  have := b.1.td
  have := p.2.1
  set V := M'.map γ'.toMonoidHom
  have hV : (V : Set Γ) = γ '' M := im.symm
  have v : IsOpenNormal V := ⟨this.map _ b.2.2.1.1, hV ▸ o⟩
  obtain ⟨B₁, b₁, l₁⟩ := exists_lone_of_mem_Om sg.2.2 v
  obtain ⟨B₂, b₂, l₂⟩ := exists_lone_of_mem_Om sh.2.2 v
  have hB := on_inf v (on_inf b₁ b₂)
  obtain ⟨A, τ, a, e, t, l⟩ := b.1.existsOpenNormalSupplement V _ (γ g) 1 v hB inf_le_left one_pos
  have := a.1
  have step (g g') (s : S0 γ γ' R g g') (l : CommutatorMemImpZpowersSup V (V ⊓ (B₁ ⊓ B₂)) 1 (γ g)) (t : (γ g)⁻¹ * τ ∈ V) :
      ∃ x x', R x x' ∧ γ x = γ' x' ∧ g⁻¹ * x ∈ M ∧ τ⁻¹ * γ x ∈ A ∧ Close γ' M' g' x' := by
    rw [← e, sup_comm] at t
    obtain ⟨y, hy, z, hz, yz⟩ := Subgroup.mem_sup_of_normal_right.1 t
    obtain ⟨u, um, rfl⟩ := hV.le hy.1
    obtain ⟨x', r, e⟩ := partner b (g * u)
    refine ⟨_, x', r, e, by simpa, ?_, star h5 b p hB s.1 s.2.1 r e (by simpa) (by simpa using hy) l⟩
    convert inv_mem hz using 1
    rw [map_mul, eq_mul_inv_of_mul_eq yz]; group
  obtain ⟨x, x', r, ex, mx, ax, cx⟩ := step g g' sg (fun y hy => l₁ y hy.2.1) t
  obtain ⟨z, z', s, ez, mz, az, cz⟩ := step h h' sh (fun y hy => l₂ y hy.2.2) (by
    have := V.mul_mem (V.inv_mem (hV.ge ⟨_, m, rfl⟩)) t
    simpa [mul_assoc] using this)
  obtain ⟨y, k, c⟩ := (cx.trans (star h5 b p a r ex s ez (by simpa [mul_assoc] using mul_mem (mul_mem (inv_mem mx) m) mz)
    (by simpa [mul_assoc] using mul_mem (inv_mem ax) az) (by simpa only [mul_inv_cancel_left] using commutatorMemImpZpowersSup_mul (le_sup_left.trans e.le) l ax))).trans cz.symm
  exact ⟨y, k, QuotientGroup.eq.1 c⟩
end GeneralLinearForms.Unique
