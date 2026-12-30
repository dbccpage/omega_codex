import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part57
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part40

namespace ProPGrothendieck.CurveTowers.W
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup ProPGrothendieck.CurveTowers.T.B
open ProPGrothendieck.CurveTowers.A.P (Su sum_cusp_degrees_eq_index)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup exists_transfer_eq_killing_powers)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem padicInt_multiplicative_eq_one_of_pow_eq_one {x : Multiplicative ℤ_[p]} {N : ℕ} (n0 : N ≠ 0) (h : x ^ N = 1) : x = 1 := by
  have k : (N : ℤ_[p]) * x.toAdd = 0 := by simpa [toAdd_pow] using congrArg toAdd h
  exact toAdd.injective ((mul_eq_zero.1 k).resolve_left (Nat.cast_ne_zero.2 n0))
theorem nr_dn {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] (c : Multiplicative ℤ_[p] →ₜ* P) (K : Subgroup P) (cl : IsClosed (K : Set P)) (N : ℕ) (h : c (ofAdd 1) ^ N ∈ K) (t : Multiplicative ℤ_[p]) : c t ^ N ∈ K :=
  PadicInt.denseRange_natCast.induction_on (p := fun s : ℤ_[p] => c (ofAdd s) ^ N ∈ K) t.toAdd (cl.preimage ((c.continuous_toFun.comp continuous_ofAdd).pow N)) fun a => by
    rw [sh_nat, ← pow_mul, mul_comm, pow_mul]
    exact pow_mem h a
theorem nr_abs {P : Type} [Group P] [TopologicalSpace P] [Pf P] {g k : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p (g + 2) (k + 1) P) (W : Subgroup P) [nW : W.Normal] (o : IsOpen (W : Set P)) (on : ∀ u : P, ∃ t, u * (T.c 0 t)⁻¹ ∈ W)
    (e : P →* Multiplicative ℤ_[p]) (c : Continuous e) (ke : ∀ b t, e (T.c b t) = 1) :
    ∃ (_ : W.FiniteIndex) (l : W →* Multiplicative ℤ_[p]), Continuous l ∧ l.transfer = e ∧ ∀ (d : W) b v t, d.1 = v * T.c b t * v⁻¹ → l d = 1 := by
  have := W.quotient_finite_of_isOpen o
  have fi : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (P ⧸ W)
  let σ : Fin (k + 2 * g + 2 + 2) ≃ Fin k ⊕ Fin (g + 2) ⊕ Fin (g + 2) := (finCongr (by omega : k + 2 * g + 2 + 2 = k + ((g + 2) + (g + 2)))).trans (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))
  obtain ⟨l, cl, tr, K, nK, cK, hK, kl⟩ := exists_transfer_eq_killing_powers (Fe_cusps_succ_and_surface_generators T σ) (MonoidHom.id P) Topology.IsOpenEmbedding.id W o e c (Sum.elim (fun _ => W.index) (fun _ => 0) ∘ σ) fun i x => by
    rcases h : σ i with b | b
    · exact ⟨x⁻¹ * T.c b.succ (ofAdd 1) ^ W.index * x, nW.conj_mem' _ (Subgroup.pow_index_mem W _) x, by simp [h], by simp [ke]⟩
    · exact ⟨1, one_mem _, by simp [h], map_one e⟩
  have cm : ∀ s t, T.c 0 s * T.c 0 t * (T.c 0 s)⁻¹ = T.c 0 t := fun s t => by rw [← map_mul, mul_comm, map_mul, mul_inv_cancel_right]
  have cj : ∀ (z : P) t (m : T.c 0 t ∈ W) (m' : z * T.c 0 t * z⁻¹ ∈ W), l ⟨_, m'⟩ = l ⟨_, m⟩ := fun z t m m' => by
    obtain ⟨s, hs⟩ := on z
    have e1 : (⟨_, m'⟩ : W) = ⟨_, hs⟩ * ⟨_, m⟩ * ⟨_, hs⟩⁻¹ := Subtype.ext (by
      have := cm s t
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv]
      calc z * T.c 0 t * z⁻¹ = z * (T.c 0 s)⁻¹ * (T.c 0 s * T.c 0 t * (T.c 0 s)⁻¹) * (T.c 0 s * z⁻¹) := by group
        _ = _ := by rw [this])
    rw [e1, map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
  refine ⟨fi, l, cl, tr, fun d b v t h => ?_⟩
  induction b using Fin.cases with
  | zero =>
    have m' : v * T.c 0 t * v⁻¹ ∈ W := h ▸ d.2
    have m : T.c 0 t ∈ W := by simpa [mul_assoc] using nW.conj_mem' _ m' v
    obtain ⟨τ, hτ⟩ := CurveTowers.F.exists_transfer_eq_prod_conjNormal (A := Multiplicative ℤ_[p]) W
    have q := hτ l ⟨_, m⟩
    have q2 : ∀ z : P, l (MulAut.conjNormal z (⟨_, m⟩ : W)) = l ⟨_, m⟩ := fun z => (congrArg l (Subtype.ext (MulAut.conjNormal_apply z _))).trans (cj z t m (nW.conj_mem _ m z))
    rw [tr, ke, Finset.prod_congr rfl fun x _ => q2 (τ x), Finset.prod_const] at q
    rw [show d = ⟨_, m'⟩ from Subtype.ext h, cj v t m m']
    exact padicInt_multiplicative_eq_one_of_pow_eq_one (Finset.card_ne_zero.2 Finset.univ_nonempty) q.symm
  | succ b =>
    have a := hK (σ.symm (.inl b))
    simp only [Function.comp, Equiv.apply_symm_apply, Sum.elim_inl] at a
    refine padicInt_multiplicative_eq_one_of_pow_eq_one fi.index_ne_zero ((map_pow l d _).symm.trans (kl _ ?_))
    change ((d ^ W.index : W) : P) ∈ K
    rw [Subgroup.coe_pow, h, conj_pow]
    exact nK.conj_mem _ (nr_dn _ K cK _ a t) v
variable {Y : Su p} {γ r : ℕ}
theorem nr_cs (S : CuspidalExtension.ProPSurfaceGroup p (γ + 2) (r + 1) Y.Q) (B : OpenSubgroup Y.Q) (j : Fin (r + 1)) (o : Y.Q) : ∃ (g k : ℕ) (T : CuspidalExtension.ProPSurfaceGroup p (g + 2) (k + 1) B.toSubgroup) (i : _) (q : _) (e : _) (u : Fin (k + 1) → ℤ_[p]ˣ) (v : Fin (k + 1) → B.toSubgroup),
    IsOpenSubgroupCusps S B.toSubgroup i q e ∧ (i 0 = j ∧ ∃ w ∈ B, ∃ t, o = w * q 0 * S.c j t) ∧ ∀ b t, q b * S.c (i b) (ofAdd (p ^ e b * t)) * (q b)⁻¹ = (v b * T.c b (ofAdd (u b * t)) * (v b)⁻¹ : B.toSubgroup) := by
  have : Pf Y.Q := {}
  obtain ⟨⟨k, i, q, e, cs⟩, H⟩ := wt_SH p _ _ _ S B.toSubgroup (by omega) r.succ_pos B.isOpen
  obtain ⟨b, hb⟩ := (cs.2 j o).exists
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.pos.ne'
  have cs' : IsOpenSubgroupCusps S B.toSubgroup (i ∘ Equiv.swap 0 b) (q ∘ Equiv.swap 0 b) (e ∘ Equiv.swap 0 b) := ⟨fun c => cs.1 _, fun c x => ((Equiv.swap 0 b).existsUnique_congr fun _ => .rfl).2 (cs.2 c x)⟩
  obtain ⟨⟨h, T, n, c⟩, -⟩ := H _ _ _ _ cs'
  choose u v c using c
  have c3 : k + 1 ≤ B.toSubgroup.index * (r + 1) := by
    rw [← Fintype.card_fin (k + 1), ← Fintype.card_congr (Equiv.sigmaFiberEquiv i), Fintype.card_sigma, mul_comm]
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => show Fintype.card {b // i b = j} ≤ B.toSubgroup.index by
      rw [← sum_cusp_degrees_eq_index cs j, ← Finset.card_univ, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun _ _ => Nat.one_le_pow _ _ hp.out.pos
  have := Nat.le_mul_of_pos_left (2 * γ + 2) (Nat.pos_of_ne_zero (@Subgroup.index_ne_zero_of_finite _ _ _ (B.toSubgroup.quotient_finite_of_isOpen B.isOpen)))
  rw [show 2 * (γ + 2) + (r + 1) - 2 = 2 * γ + 2 + (r + 1) by omega, mul_add] at n
  obtain ⟨h, rfl⟩ : ∃ x, h = x + 2 := ⟨h - 2, by omega⟩
  exact ⟨h, k, T, _, _, _, u, v, cs', by simpa using hb, fun b => map_apply_ofAdd_eq_conj_of_one ((S.c _).comp (padicScalingHom _)) (ContinuousMonoidHom.comp ⟨B.toSubgroup.subtype, continuous_subtype_val⟩ (T.c b))
    (MulAut.conj _).toMonoidHom ((continuous_const_mul _).mul_const _) (u b) (v b) (Eq.trans (congrArg (fun x => _ * S.c _ (ofAdd x) * _) (mul_one _)) (c b).symm)⟩
theorem not_cuspIsIndexedIn_empty {γ : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q} {B : Subgroup Y.Q} {i q} : ¬ CuspIsIndexedIn S B ∅ i q := fun ⟨_, _, h, _⟩ => by simp at h
theorem nr_one : ForAllSurfaceGroupSubgroups fun _ _ Y _ _ S _ B => ∀ e : B →* _, HasUnitResiduesAt S ∅ e → ∀ (O : OpenSubgroup Y.Q) i (q : Y.Q), O.toSubgroup ≤ B → (O.toSubgroup.subgroupOf B).Normal → SubgroupPairCondition₂ {d | ∃ x, d = q * S.c i x * q⁻¹} O B →
    ∃ l : O.toSubgroup →* _, HasUnitResiduesAt S ∅ l ∧ NormCongruentModulo e l 0 := by
  intro p _ Y γ r S t re B e rz O j o le nO on
  obtain ⟨γ, rfl⟩ : ∃ x, γ = x + 2 := ⟨γ - 2, by have := re.1; omega⟩
  have : Pf Y.Q := {}
  have : CompactSpace B.toSubgroup := isCompact_iff_compactSpace.1 B.isClosed.isCompact
  have : Pf B.toSubgroup := {}
  obtain ⟨g, k, T, i, q, ε, u, v, cs, ⟨rfl, w, wB, t₀, rfl⟩, key⟩ := nr_cs S B j o
  have ke : ∀ b s, e (T.c b s) = 1 := fun b s => by
    have h := key b (((u b)⁻¹ : ℤ_[p]ˣ) * s.toAdd)
    rw [Units.mul_inv_cancel_left] at h
    have := rz.1.2.2 (v b * T.c b s * (v b)⁻¹) (h ▸ conj_cusp_mem_Kf_of_not_Kp (h ▸ (v b * T.c b s * (v b)⁻¹).2) not_cuspIsIndexedIn_empty)
    rwa [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left] at this
  have on' : ∀ x : B.toSubgroup, ∃ s, x * (T.c 0 s)⁻¹ ∈ O.toSubgroup.subgroupOf B := fun x => by
    obtain ⟨_, ⟨y, rfl⟩, hd⟩ := on _ (⟨w, wB⟩ * v 0 * x * (⟨w, wB⟩ * v 0)⁻¹ : B.toSubgroup).2
    rw [conj_mul_padicHom_eq_conj] at hd
    have dB : w * q 0 * S.c (i 0) y * (w * q 0)⁻¹ ∈ B := by
      have h1 := mul_mem (inv_mem (le hd)) (⟨w, wB⟩ * v 0 * x * (⟨w, wB⟩ * v 0)⁻¹ : B.toSubgroup).2
      rwa [mul_inv_rev, inv_inv, inv_mul_cancel_right] at h1
    have DB : q 0 * S.c (i 0) (ofAdd y.toAdd) * (q 0)⁻¹ ∈ B.toSubgroup := by simpa [mul_assoc] using mul_mem (mul_mem (inv_mem wB) dB) wB
    obtain ⟨y', hy⟩ := (cs.1 0 y.toAdd).1 DB
    have e3 : w * q 0 * S.c (i 0) y * (w * q 0)⁻¹ = ((⟨w, wB⟩ * v 0 * T.c 0 (ofAdd (u 0 * y')) * (⟨w, wB⟩ * v 0)⁻¹ : B.toSubgroup) : Y.Q) := by
      calc w * q 0 * S.c (i 0) y * (w * q 0)⁻¹ = w * (q 0 * S.c (i 0) (ofAdd (p ^ ε 0 * y')) * (q 0)⁻¹) * w⁻¹ := by rw [← hy, ofAdd_toAdd]; group
        _ = _ := by rw [key 0 y']; simp [mul_assoc]
    rw [e3] at hd
    have e4 : (⟨w, wB⟩ * v 0)⁻¹ * (⟨w, wB⟩ * v 0 * x * (⟨w, wB⟩ * v 0)⁻¹ * (⟨w, wB⟩ * v 0 * T.c 0 (ofAdd (u 0 * y')) * (⟨w, wB⟩ * v 0)⁻¹)⁻¹) * (⟨w, wB⟩ * v 0) = x * (T.c 0 (ofAdd (u 0 * y')))⁻¹ := by group
    exact ⟨_, e4 ▸ nO.conj_mem' _ (show (_ : B.toSubgroup) ∈ O.toSubgroup.subgroupOf B from hd) _⟩
  obtain ⟨fi, l₀, cl, tr, kl⟩ := nr_abs T (O.toSubgroup.subgroupOf B) (O.isOpen.preimage continuous_subtype_val) on' e rz.1.2.1 ke
  refine ⟨l₀.comp (Subgroup.subgroupOfEquivOfLe le).symm.toMonoidHom, ⟨Kl_Kf_of_trivial_on_conj_cusps (cl.comp (Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _)) fun d i' q' x _ hd => ?_, by simp⟩, le, fi, fun d => ?_⟩
  · obtain ⟨b, z, y, -, -, -, h⟩ := gr_dn ∅ cs key ⟨d.1, le d.2⟩ i' q' x.toAdd hd
    exact kl _ b z _ h
  · have e5 : (l₀.comp (Subgroup.subgroupOfEquivOfLe le).symm.toMonoidHom).comp (Subgroup.subgroupOfEquivOfLe le).toMonoidHom = l₀ := MonoidHom.ext fun c => congrArg l₀ ((Subgroup.subgroupOfEquivOfLe le).symm_apply_apply c)
    rw [e5, tr, sub_self]
end ProPGrothendieck.CurveTowers.W
