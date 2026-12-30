import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspAutomorphisms.ShuffleSums
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.CharacterLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.QuotientRelation

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Classical

variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P P' F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group P'] [TopologicalSpace P'] [Pf P']
  [Group F] [TopologicalSpace F] [Pf F]

theorem leadingMeasure_one_relator_eq_zero_of_invariant {A : FilledCuspSurfaceGroup p g n P F} (Λ : KernelMeasureFiltration A) (l m : P →ₜ* Multiplicative ℤ_[p]) (hl : ∀ i t, l (A.T.c i t) = 1) (hm : ∀ i t, m (A.T.c i t) = 1)
    (w : Fin (n + 1) → ℤ_[p]) (w1 : w (Fin.last n) = 1) (h : A.T.om l m + ∑ i, w i = 0) (x y : Fin g → P) (z : Fin (n + 1) → P) (u : ℤ_[p])
    (s : Fin (n + 1) → Fin (n + 1)) (hz : ∀ i, IsConj (A.T.c (s i) (ofAdd u)) (z i)) (hN : rel x y z ∈ Λ.H 1)
    (h' : ∑ i, (toAdd (l (x i)) * toAdd (m (y i)) - toAdd (l (y i)) * toAdd (m (x i))) + ∑ i, u * w (s i) = 0)
    (k : ℕ) (φ : LocallyConstant (Fin 1 → F) (ZMod (p ^ k))) (hφ : ∀ (s : F) t, φ (s • t) = φ t) : Λ.pr 1 (rel x y z) k φ = 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let r := PadicInt.toZModPow (p := p) k
  have : Finite (mu_H (ZMod (p ^ k))) := Finite.of_equiv _ mu_e.symm
  let f (q : P) : mu_H (ZMod (p ^ k)) := ⟨r (toAdd (l q)), 0, r (toAdd (m q)), 0, 0⟩
  obtain ⟨t, ⟨t0, t1, t2, t3⟩, -⟩ := A.T.univ (mu_H (ZMod (p ^ k))) (IsPGroup.of_card (n := k + (k + (k + (k + k)))) (by
    rw [Nat.card_congr mu_e]; simp [pow_add])) (fun i => f (A.T.a i)) (fun i => f (A.T.b i)) (fun i => mu_c (ofAdd (r (w i)))) (by
      rw [rel_central_eq_one_iff_sum_eq_zero]; simpa [ProPSurfaceGroup.om, f] using congrArg r h)
  have lc (l : P →ₜ* Multiplicative ℤ_[p]) : IsLocallyConstant fun q => r (toAdd (l q)) := (isLocallyConstant_toZModPow₉ k).comp_continuous (by fun_prop)
  have e := locallyConstant_hom_ext_of_dense_closure A.T.dense (mu_p.comp t) (MonoidHom.mk' (fun q => mu_p (f q)) fun a b => by simp [mu_p, f, ← ofAdd_add])
    (t0.comp mu_p) (((lc l).prodMk ((IsLocallyConstant.const 0).prodMk ((lc m).prodMk (IsLocallyConstant.const 0)))).comp ofAdd) (by
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact congrArg mu_p (t1 i)
      · exact congrArg mu_p (t2 i)
      · refine (congrArg mu_p (t3 i)).trans ?_
        simp [mu_p, mu_c, f, hl, hm])
  have e' (q) : ((t q).x, (t q).x', (t q).y, (t q).y') = ((f q).x, (f q).x', (f q).y, (f q).y') := DFunLike.congr_fun e q
  simp only [Prod.mk.injEq] at e'
  let _ : TopologicalSpace (mu_H (ZMod (p ^ k))) := ⊥
  have : DiscreteTopology (mu_H (ZMod (p ^ k))) := ⟨rfl⟩
  have sc : ∀ i (v : ℤ_[p]), t (A.T.c i (ofAdd v)) = mu_c (ofAdd (r (v * w i))) := fun i v => by
    refine PadicInt.denseRange_natCast.induction_on v (isClosed_eq ?_ ?_) fun m => ?_
    · exact t0.continuous.comp ((A.T.c i).continuous.comp continuous_ofAdd)
    · exact (((isLocallyConstant_toZModPow₉ k).comp_continuous (f := fun v => v * w i) (by fun_prop)).comp fun z => mu_c (ofAdd z)).continuous
    · rw [← nsmul_one, ofAdd_nsmul, map_pow, map_pow, t3, ← map_pow, ← ofAdd_nsmul]; simp
  have h2 : t (rel x y z) = 1 := by
    rw [map_rel, show (fun i => t (z i)) = _ from funext fun i => eq_central_of_isConj _ _ (sc (s i) u ▸ t.map_isConj (hz i)), rel_central_eq_one_iff_sum_eq_zero]
    simp only [e']
    simpa [f] using congrArg r h'
  let o : LocallyConstant (Fin 1 → F) (ZMod (p ^ k)) := .const _ 1
  let K : Subgroup P :=
    { carrier := {q | q ∈ Λ.H 1 ∧ t q = mu_c (ofAdd (Λ.pr 1 q k o))}
      one_mem' := ⟨one_mem _, by rw [(Λ.ker 1 1 (one_mem _)).1 (one_mem _)]; simp⟩
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, by rw [map_mul, a.2, b.2, Λ.mul _ _ _ _ a.1 _ b.1, ofAdd_add, map_mul]⟩
      inv_mem' := fun a => ⟨inv_mem a.1, by rw [map_inv, a.2, filtration_pr_inv₂ Λ _ _ _ _ a.1, ofAdd_neg, map_inv]⟩ }
  have : K.Normal := ⟨fun q a x => ⟨(Λ.no _).conj_mem _ a.1 x, by
    rw [filtration_pr_conj₂ Λ _ _ o o _ _ a.1 fun t => by simp [o]]
    exact eq_central_of_isConj _ _ (a.2 ▸ t.map_isConj (isConj_iff.2 ⟨x, rfl⟩))⟩⟩
  have h3 : rel x y z ∈ K := closure_minimal (t := (K : Set P)) (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2
    ⟨Λ.one.ge (map_lastCusp_eq_one A 1), (t3 _).trans (by rw [w1]; exact congrArg _ (congrArg _ ((mul_one _).symm.trans (Λ.pt 1 k o).symm)))⟩))
    ((Λ.cl 1).inter (isClosed_eq t0.continuous ((Λ.lc 1 k o).comp fun z => mu_c (ofAdd z)).continuous)) (A.ker.le (Λ.one.le hN))
  have h4 : Λ.pr 1 (rel x y z) k o = 0 := congrArg mu_H.z (h3.2.symm.trans h2)
  rw [(Λ.ms _ _ hN).2 k k (AddMonoidHom.mulRight (φ 1)) o φ fun t => ?_, h4, map_zero]
  rw [← hφ (t 0) 1]
  exact (congrArg φ (funext fun i => by rw [Subsingleton.elim i 0]; simp)).trans (one_mul _).symm

theorem pairingCuspConjugacy_key (fj : FiltrationBracketsExactImage) (A : FilledCuspSurfaceGroup p g n P F) (A' : FilledCuspSurfaceGroup p g n P' F) (u : ℤ_[p]ˣ) (s : Equiv.Perm (Fin n))
    (hs : ∀ i, IsConj (A'.φ (A'.T.c (s i).castSucc (ofAdd (u : ℤ_[p])))) (A.φ (A.T.c i.castSucc (ofAdd 1))))
    (ho : n = 0 → ∀ l m : F →ₜ* Multiplicative ℤ_[p], A.T.om (l ∘ A.φ) (m ∘ A.φ) = u * A'.T.om (l ∘ A'.φ) (m ∘ A'.φ)) :
    ∃ t : P →ₜ* P', Function.Surjective t ∧ (∀ q, A'.φ (t q) = A.φ q) ∧ (∃ q ∈ A'.N, t (A.c 1) = q * A'.c u * q⁻¹) ∧
      ∀ i, IsConj (A'.T.c (s i).castSucc (ofAdd (u : ℤ_[p]))) (t (A.T.c i.castSucc (ofAdd 1))) := by
  obtain ⟨Λ, -, -, -, h4⟩ := fj p g n P' F A'
  obtain ⟨S, Sa, Sb, Sc⟩ := quotientRelation_QS_holds p g n P F A
  choose L hL using A'.onto
  choose y hy using fun i => isConj_iff.1 (hs i)
  let z : Fin (n + 1) → P' := Fin.snoc (fun i => L (y i) * A'.T.c (s i).castSucc (ofAdd (u : ℤ_[p])) * (L (y i))⁻¹) (A'.c u)
  have z1 : ∀ i : Fin n, A'.φ (z i.castSucc) = S.c i (ofAdd 1) := fun i => by simp [z, hL, hy, Sc]
  have z2 : z (Fin.last n) = A'.c u := by simp [z]
  let s' : Fin (n + 1) → Fin (n + 1) := Fin.snoc (fun i => (s i).castSucc) (Fin.last n)
  have z3 : ∀ i, IsConj (A'.T.c (s' i) (ofAdd (u : ℤ_[p]))) (z i) := fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [s', z, Fin.snoc_last]; exact .refl _
    · simp only [s', z, Fin.snoc_castSucc]; exact isConj_iff.2 ⟨_, rfl⟩
  have hN : rel (fun i => L (S.a i)) (fun i => L (S.b i)) z ∈ Λ.H 1 := Λ.one.ge (by
    change A'.φ.toMonoidHom _ = 1
    rw [map_rel, relator_eq_castSucc_mul_last, ← S.one]
    change rel (fun i => A'.φ _) (fun i => A'.φ _) (fun i => A'.φ _) * A'.φ _ = _
    simp only [hL, z1, z2, map_lastCusp_eq_one, mul_one])
  obtain ⟨a, b, c, hab, hc, hrel⟩ := h4 S _ _ z u 0 (fun i => hL _) (fun i => hL _) z1 ⟨1, one_mem _, by simp [z2]⟩ hN (by
    cases n with
    | zero =>
      obtain ⟨g, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by have := A.hyp; omega⟩
      obtain ⟨S', Ta, Tb, -⟩ := quotientRelation_QS_holds p _ _ P' F A'
      obtain ⟨l, m, h⟩ := pairing_exists_cupForm_eq_one surfaceGroupBasicProperties_holds S'
      have e : A'.T.om (m ∘ A'.φ) (l ∘ A'.φ) = -1 := by
        rw [← h, ProPSurfaceGroup.om, ProPSurfaceGroup.om, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [Ta, Tb, Function.comp]; ring
      have k : ∀ (l : F →ₜ* Multiplicative ℤ_[p]) i t, l.comp A'.φ (A'.T.c i t) = 1 := fun l i t => by
        rw [Subsingleton.elim (α := Fin 1) i (Fin.last 0)]
        exact (congrArg l (map_lastCusp_eq_one A' (toAdd t))).trans (map_one l)
      refine leadingMeasure_one_relator_eq_zero_of_invariant Λ (m.comp A'.φ) (l.comp A'.φ) (k m) (k l) 1 rfl ((congrArg (· + _) e).trans (by simp)) _ _ z u s' z3 hN ?_
      have := ho rfl m l
      rw [e] at this
      simp only [ProPSurfaceGroup.om, Function.comp, ← Sa, ← Sb] at this
      simp [hL, this, -Finset.sum_sub_distrib]
    | succ n =>
      refine leadingMeasure_one_relator_eq_zero_of_invariant Λ 1 1 (fun _ _ => rfl) (fun _ _ => rfl) (Fin.snoc (Pi.single 0 (-1)) 1) (by simp) (by simp [ProPSurfaceGroup.om, Fin.sum_univ_castSucc (n := n + 1)]) _ _ z u s' z3 hN ?_
      rw [← Finset.mul_sum, Fin.sum_univ_castSucc (n := n + 1)]
      simp only [s', Fin.snoc_castSucc, Fin.snoc_last]
      rw [Equiv.sum_comp s]; simp)
  rw [zero_add, Λ.one] at hab hc
  obtain ⟨t, ⟨ta, tb, tc⟩, -⟩ := surfaceUniversalProperty_holds p g (n + 1) P A.T P' A'.T.pro _ _ _ hrel
  have hq : ∀ q, A'.φ (t q) = A.φ q := DFunLike.congr_fun (continuous_hom_ext_of_topological_generators A.T.dense (A'.φ.comp t).toMonoidHom A.φ.toMonoidHom (A'.φ.comp t).continuous A.φ.continuous fun x hx => by
    change A'.φ (t x) = A.φ x
    rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · rw [ta, map_mul, show A'.φ _ = 1 from (hab i).1, one_mul, hL, Sa]
    · rw [tb, map_mul, show A'.φ _ = 1 from (hab i).2, one_mul, hL, Sb]
    · simp only [tc, map_mul, map_inv, show A'.φ _ = 1 from hc i, one_mul, inv_one, mul_one]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [z2, map_lastCusp_eq_one]; exact (map_lastCusp_eq_one A 1).symm
      · rw [z1, Sc])
  have tl : t (A.c 1) = c (Fin.last n) * A'.c u * (c (Fin.last n))⁻¹ := by rw [FilledCuspSurfaceGroup.c, tc, z2]
  refine ⟨t, fun q => ?_, hq, ⟨_, hc _, tl⟩, fun i => ?_⟩
  · have hd := (finite_quotients_auxiliary_lemma_holds p P' A'.T.pro t.toMonoidHom.range).1 fun l hl h0 => by
      have h1 : ∀ q, l (t q) = 1 := fun q => h0 _ ⟨q, rfl⟩
      have h5 : l (A'.c 1) = 1 := by
        have := (congrArg l (map_apply_ofAdd_eq_conj_of_one _ _ t.toMonoidHom t.continuous (u : ℤ_[p]) _ tl ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))).symm.trans (h1 _)
        rwa [map_mul, map_mul, map_inv, mul_inv_cancel_comm, Units.mul_inv] at this
      ext q
      obtain ⟨x, hx⟩ := A.onto (A'.φ q)
      have h6 : t x * q⁻¹ ∈ (l.ker : Set P') := closure_minimal (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 h5))
        (hl.isClosed_fiber 1) (A'.ker.le (show A'.φ _ = 1 by simp [hq, hx]))
      simpa [h1] using h6
    exact ((isCompact_range t.continuous_toFun).isClosed.closure_subset (hd q) :)
  · have := z3 i.castSucc
    simp only [s', Fin.snoc_castSucc] at this
    exact this.trans (isConj_iff.2 ⟨_, (tc _).symm⟩)
end ProPGrothendieck.CuspidalExtension
