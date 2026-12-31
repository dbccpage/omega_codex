import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.SplitKernel
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.MatrixRestriction
noncomputable section
namespace ArtinSoluble.R.Divides.Stalk
open Bundle Matrix RelFitting
open scoped Classical
variable {R S A A' P G I E : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing A'] [Algebra R A] [Algebra S A]
  [Group G] [AddCommGroup E] {u : R} {W : Bundle u P G} (N : Subgroup G) [Fintype (G ⧸ N)] (Q : Finset P)
  {T : Submonoid R} {m n n' : ℕ}

def fin (Q : Finset I) (v : I → G → E) (a : Q × G ⧸ N) : E := v a.1 a.2.out

abbrev K2 := Q.disjSum Q × G ⧸ N

variable (d : (Fin n → S) →ₗ[S] Fin n' → S) (α : (Fin n → S) →ₗ[S] P ⊕ P → G → A) (β : (Fin n' → S) →ₗ[S] P → G → A)

def vec (y : Fin n' → S) (v : P ⊕ P → G → A) : Fin n' ⊕ K2 N Q → A := Sum.elim (algebraMap S A ∘ y) (fin N _ v)

def coneFirstMatrix : Matrix (Fin n' ⊕ K2 N Q) (Fin n) A := .of fun i j => vec N Q (d (Pi.single j 1)) (α (Pi.single j 1)) i

def coneSecondMatrix : Matrix (Q × G ⧸ N) (Fin n' ⊕ K2 N Q) A :=
  .of fun k => Sum.elim (fun j => fin N Q (β (Pi.single j 1)) k)
    fun a => if a = (⟨.inl k.1.1, Finset.inl_mem_disjSum.2 k.1.2⟩, k.2) then -1 else 0

variable {N Q}

variable (A n') in
def coneEquationMatrix (c : Matrix (K2 N Q) (K2 N Q) R) : Matrix (K2 N Q) (Fin n' ⊕ K2 N Q) A := fromCols 0 (c.map (algebraMap R A))

variable (W m) in
def IsEqn (t : R) (c : Matrix (K2 N Q) (K2 N Q) R) : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module R E], (∀ x : E, u ^ m • x = 0) →
    (∀ v : P ⊕ P → G → E, W.Mem N Q v → mvec c (fin N _ v) = 0) ∧
      ∀ w : K2 N Q → E, ∃ v, W.Mem N Q v ∧ fin N _ v = t • w - mvec c w

theorem exists_isEqn {B} (h : W.SplitOn B N Q T) (m) : ∃ t ∈ T, ∃ c : Matrix (K2 N Q) (K2 N Q) R, IsEqn W m t c := by
  obtain ⟨t, ht, π, hπ⟩ := h.out m
  obtain ⟨c, hc⟩ : ∃ c : Matrix (K2 N Q) (K2 N Q) R, ∀ (E : Type) [AddCommGroup E] [Module R E] (w : K2 N Q → E),
      mvec c w = t • w - fin N _ (∑ a, tens (π (delta R a)) (w a)) :=
    ⟨.of fun a b => (if a = b then t else 0) - fin N _ (π (delta R b)) a, fun E _ _ w => by
      funext a; simp [mvec, fin, sub_smul]⟩
  refine ⟨t, ht, c, fun E _ _ hE => ⟨fun v hv => ?_, fun w => ⟨∑ a, tens (π (delta R a)) (w a),
    (W.sec R N Q E).sum_mem fun a _ => Mem.tens (hπ.mem _) (hπ.isFn _) (hE _), by rw [hc, sub_sub_cancel]⟩⟩⟩
  rw [hc, sub_eq_zero]
  exact (congrArg (fin N (Q.disjSum Q)) (hπ.op_eq hE hv)).symm

theorem fin_inj {Q : Finset I} {v v' : I → G → E} (h : IsFn N Q v) (h' : IsFn N Q v') (e : fin N Q v = fin N Q v') :
    v = v' :=
  (h.sum_delta (R := ℤ)).symm.trans ((congrArg (fun w : _ → E => ∑ a, tens (delta ℤ a) (w a)) e).trans h'.sum_delta)

theorem lin (l : (Fin n → S) →ₗ[S] I → G → A) (x i g) : l x i g = ∑ j, l (Pi.single j 1) i g * algebraMap S A (x j) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  simp only [Algebra.smul_def, mul_comm]

theorem coneFirstMatrix_mulVec (x) : coneFirstMatrix N Q d α *ᵥ (algebraMap S A ∘ x) = vec N Q (d x) (α x) := by
  ext (i | a)
  · rw [← LinearMap.toMatrix'_mulVec d x]
    simp [coneFirstMatrix, vec, mulVec, dotProduct, -LinearMap.toMatrix'_mulVec]
  · exact (lin α x _ _).symm

theorem coneSecondMatrix_mulVec (y v) : coneSecondMatrix N Q β *ᵥ vec N Q y v = fin N Q (β y) - fin N Q (v ∘ .inl) := by
  funext k
  simp [coneSecondMatrix, vec, mulVec, dotProduct, fin, lin β y, sub_eq_add_neg]

theorem coneEquationMatrix_mulVec [Module R E] [Module A E] [IsScalarTower R A E] (c : Matrix (K2 N Q) (K2 N Q) R) (w : _ → E) :
    mvec (coneEquationMatrix A n' c) w = mvec c (w ∘ .inr) := by
  funext k; simp [coneEquationMatrix, mvec]

theorem vec_smul (s : S) (y : Fin n' → S) (v : P ⊕ P → G → A) :
    vec N Q (s • y) (s • v) = algebraMap S A s • vec N Q y v := by
  ext (i | a) <;> simp [vec, fin, Algebra.smul_def]

def changeCoefficients₂ {H H' : Type} [AddCommGroup H] [Module S H] [AddCommGroup H'] [Module S H'] (κ : H →ₗ[S] H')
    (l : (Fin n → S) →ₗ[S] I → G → H) : (Fin n → S) →ₗ[S] I → G → H' := (κ.compLeft G).compLeft I ∘ₗ l

theorem map_mat [Algebra R S] [IsScalarTower R S A] [Algebra R A'] [Algebra S A'] [IsScalarTower R S A']
    (f : A →ₐ[S] A') (c : Matrix (K2 N Q) (K2 N Q) R) :
    SplitKer ((coneFirstMatrix N Q d α).map f.toRingHom) ((coneSecondMatrix N Q β).map f.toRingHom) ((coneEquationMatrix A n' c).map f.toRingHom) =
      SplitKer (coneFirstMatrix N Q d (changeCoefficients₂ f.toLinearMap α)) (coneSecondMatrix N Q (changeCoefficients₂ f.toLinearMap β)) (coneEquationMatrix A' n' c) := by
  congr 1
  · ext (i | a) j <;> simp [coneFirstMatrix, vec, fin, changeCoefficients₂]
  · ext k (i | a) <;> simp [coneSecondMatrix, fin, changeCoefficients₂, apply_ite f]
  · ext k (i | a) <;> simp [coneEquationMatrix]

variable {d α β} {t : R} {c : Matrix (K2 N Q) (K2 N Q) R}

theorem coneSecondMatrix_mul_coneFirstMatrix (comm : ∀ x, β (d x) = α x ∘ .inl) : coneSecondMatrix N Q β * coneFirstMatrix N Q d α = 0 :=
  funext₂ fun k j => congrFun ((coneSecondMatrix_mulVec β (d (Pi.single j 1)) (α (Pi.single j 1))).trans
    (sub_eq_zero.2 (congrArg _ (comm _)))) k

variable (hc : IsEqn W m t c) (hu : algebraMap R A (u ^ m) = 0) (mem : ∀ x, W.Mem N Q (α x))
include hc hu mem

theorem coneEquationMatrix_mul_coneFirstMatrix : coneEquationMatrix A n' c * coneFirstMatrix N Q d α = 0 :=
  funext₂ fun k j => congrFun ((coneEquationMatrix_mulVec (A := A) c (vec N Q (d (Pi.single j 1)) (α (Pi.single j 1)))).trans
    ((hc A fun x => by rw [Algebra.smul_def, hu, zero_mul]).1 _ (mem _))) k

theorem splitKer_of_exact (comm : ∀ x, β (d x) = α x ∘ .inl) (hβ : ∀ y, IsFn N Q (β y))
    (ht : IsUnit (algebraMap R A t)) {T : Submonoid S} (hT : ∀ s ∈ T, IsUnit (algebraMap S A s))
    (frac : ∀ a : A, ∃ s ∈ T, ∃ x, algebraMap S A x = s • a)
    (inj : ∀ x, algebraMap S A ∘ d x = 0 → α x = 0 → algebraMap S A ∘ x = 0)
    (mid : ∀ y v, W.Mem N Q v → β y = v ∘ .inl →
      ∃ s ∈ T, ∃ x, algebraMap S A ∘ d x = algebraMap S A ∘ (s • y) ∧ α x = s • v)
    (surj : ∀ z, IsFn N Q z → ∃ s ∈ T, ∃ y v, W.Mem N Q v ∧ β y - v ∘ .inl = s • z) :
    SplitKer (coneFirstMatrix N Q d α) (coneSecondMatrix N Q β) (coneEquationMatrix A n' c) := by
  obtain ⟨c1, c2⟩ := hc A fun x => by rw [Algebra.smul_def, hu, zero_mul]
  have c3 : ∀ w, coneEquationMatrix A n' c *ᵥ w = mvec c (w ∘ .inr) := coneEquationMatrix_mulVec (A := A) c
  have fr : ∀ {k} (a : Fin k → A), ∃ (s : Aˣ) (x : Fin k → S), algebraMap S A ∘ x = s.1 • a := fun a => by
    obtain ⟨s, hs, h⟩ := common_denom (fun i => frac (a i)) fun i s r ⟨x, hx⟩ =>
      ⟨r * x, by rw [mul_smul, ← hx, map_mul, Algebra.smul_def]⟩
    choose x hx using h
    exact ⟨(hT s hs).unit, x, funext fun i => (hx i).trans (Algebra.smul_def _ _)⟩
  obtain ⟨t', ht'⟩ := ht.exists_left_inv
  have ht1 : ∀ w : K2 N Q → A, t' • t • w = w := fun w => by rw [← algebraMap_smul A t, smul_smul, ht', one_smul]
  refine .of_exact (coneSecondMatrix_mul_coneFirstMatrix comm) (coneEquationMatrix_mul_coneFirstMatrix hc hu mem) (t' • fromRows 0 1) (ext_iff_mulVec.2 fun w => ?_)
    (fun a ha => ?_) (fun w hb hw => ?_) fun z => ?_
  · obtain ⟨v, hv, e⟩ := c2 (w ∘ .inr)
    have h0 : ∀ w : K2 N Q → A, mvec c w = c.map (algebraMap R A) *ᵥ w := fun w => by
      funext k; simp [mvec, mulVec, dotProduct, Algebra.smul_def]
    have h1 := c1 v hv
    rw [e, h0, mulVec_sub, mulVec_smul, sub_eq_zero, ← h0, ← h0] at h1
    rw [← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_smul, c3, c3, fromRows_mulVec, Sum.elim_comp_inr,
      one_mulVec, ← h1, ht1]
  · obtain ⟨s, x, hx⟩ := fr a
    have h1 : vec N Q (d x) (α x) = 0 := by rw [← coneFirstMatrix_mulVec, hx, mulVec_smul, ha, smul_zero]
    exact s.isUnit.smul_eq_zero.1 (hx.symm.trans
      (inj x (congrArg (· ∘ Sum.inl) h1) (fin_inj (mem x).isFn .zero (congrArg (· ∘ Sum.inr) h1))))
  · obtain ⟨s, y, v, hv, e⟩ : ∃ (s : Aˣ) (y : Fin n' → S) (v : _), W.Mem N Q v ∧ vec N Q y v = s.1 • w := by
      obtain ⟨s, y, hy⟩ := fr (w ∘ .inl)
      obtain ⟨v, hv, e⟩ := c2 (w ∘ .inr)
      rw [← c3, hw, sub_zero] at e
      refine ⟨s, y, s.1 • t' • v, (hv.smul _).smul _, funext ?_⟩
      rintro (i | a)
      exacts [congrFun hy i, congrArg (s.1 * · a) ((congrArg (t' • ·) e).trans (ht1 _))]
    obtain ⟨r, hr, x, h1, h2⟩ := mid y v hv (fin_inj (hβ y) hv.isFn.inl (by
      rw [← sub_eq_zero, ← coneSecondMatrix_mulVec, e, mulVec_smul, hb, smul_zero]))
    obtain ⟨k, hk⟩ := ((hT r hr).mul s.isUnit).exists_left_inv
    refine ⟨k • (algebraMap S A ∘ x), ?_⟩
    rw [mulVec_smul, coneFirstMatrix_mulVec, vec, h1, h2, ← vec, vec_smul, e, smul_smul _ s.1, smul_smul, hk, one_smul]
  · obtain ⟨z, hz, rfl⟩ : ∃ v, IsFn N Q v ∧ fin N Q v = z :=
      ⟨fun q g => if h : q ∈ Q then z (⟨q, h⟩, g) else 0, ⟨fun q h g => dif_neg h, fun q g n hn => by simp [hn]⟩,
        funext fun a => by simp [fin]⟩
    obtain ⟨s, hs, y, v, hv, e⟩ := surj z hz
    obtain ⟨k, hk⟩ := (hT s hs).exists_left_inv
    refine ⟨k • vec N Q y v, ?_, ?_⟩
    · rw [mulVec_smul, c3, vec, Sum.elim_comp_inr, c1 v hv, smul_zero]
    · rw [mulVec_smul, coneSecondMatrix_mulVec, show fin N Q (β y) - fin N Q (v ∘ .inl) = s • fin N Q z from congrArg (fin N Q) e,
        ← algebraMap_smul A s, smul_smul, hk, one_smul]

theorem inFitt_of_splitKer (H : SplitKer (coneFirstMatrix N Q d α) (coneSecondMatrix N Q β) (coneEquationMatrix A n' c))
    (g1 : G → Module.End S (Fin n → S)) (g2 : G → Module.End S (Fin n' → S)) (hg : ∀ g x, d (g1 g x) = g2 g (d x))
    (hom : ∀ g, ∃ h : (Fin n' → S) →ₗ[S] P ⊕ P → G → A, ∀ x, α (g1 g x) = Bundle.act g (α x) + h (d x)) (η : G →* A) :
    InFitt W N Q η (minorIdeal (twistRels (algebraMap S A) d.toMatrix' (fun g => LinearMap.toMatrix' (g1 g)) η)) := by
  intro E _ _ _ _ v hv hs he hgen
  obtain ⟨r, σ, τ, h1, h2⟩ := H
  let ap {k k'} (f : (Fin k → S) →ₗ[S] Fin k' → S) (x : Fin k → E) := mvec (f.toMatrix'.map (algebraMap S A)) x
  let ev {k} (l : (Fin k → S) →ₗ[S] P ⊕ P → G → A) (x : Fin k → E) (i g) := ∑ j, l (Pi.single j 1) i g • x j
  have ev_ap : ∀ {k k'} (f : (Fin k → S) →ₗ[S] Fin k' → S) l x i g,
      ev l (ap f x) i g = ∑ j, l (f (Pi.single j 1)) i g • x j := fun f l x i g => by
    simp only [ev, ap, mvec, lin l (f _), Finset.smul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp [mul_smul]
  have hA : ∀ x, mvec (coneFirstMatrix N Q d α) x = Sum.elim (ap d x) (fin N _ (ev α x)) := fun x => by
    ext (i | a) <;> simp [mvec, coneFirstMatrix, vec, fin, ap, ev]
  let w : Fin n' ⊕ K2 N Q → E := Sum.elim 0 (fin N _ v)
  obtain ⟨x, hx⟩ : ∃ x, mvec (coneFirstMatrix N Q d α) x = w := by
    have h3 : mvec (coneSecondMatrix N Q β) w = 0 := by funext k; simp [mvec, coneSecondMatrix, w, fin, hs]
    have h4 : mvec (coneEquationMatrix A n' c) w = 0 :=
      (coneEquationMatrix_mulVec c w).trans ((hc E fun x => by rw [← algebraMap_smul A, hu, zero_smul]).1 v hv)
    have h5 : ∀ X Y : Matrix (Fin n' ⊕ K2 N Q) (Fin n' ⊕ K2 N Q) A, mvec (X + Y) w = mvec X w + mvec Y w :=
      fun X Y => funext fun i => by simp only [mvec, Matrix.add_apply, add_smul, Finset.sum_add_distrib, Pi.add_apply]
    refine ⟨mvec r w, Eq.trans ?_ (matVec_one (R := A) w)⟩
    rw [← h2, h5, h5, matVec_mul, matVec_mul, matVec_mul, h3, h4]
    funext i; simp [mvec]
  have hd : ap d x = 0 := congrArg (· ∘ Sum.inl) ((hA x).symm.trans hx)
  obtain rfl : ev α x = v := fin_inj (N := N) (Q := Q.disjSum Q)
    ⟨fun i hi g => by simp [ev, (mem _).isFn.supp i hi], fun i g n hn => by simp [ev, (mem _).isFn.inv i g n hn]⟩
    hv.isFn (congrArg (· ∘ Sum.inr) ((hA x).symm.trans hx))
  refine minorIdeal_le_fitt (x := x) ((solves_twistRels _ _ _ _ _).2 ⟨congrFun hd, fun g => congrFun
    (?_ : η g • ap (g1 g) x = x)⟩)
    (hgen _ fun i g => sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  refine Function.LeftInverse.injective (g := mvec r) (f := mvec (coneFirstMatrix N Q d α))
    (fun y => by rw [← matVec_mul, h1, matVec_one]) ?_
  rw [hx, show ∀ y : Fin n → E, mvec (coneFirstMatrix N Q d α) (η g • y) = η g • mvec (coneFirstMatrix N Q d α) y from fun y => by
    funext i; simp [mvec, Finset.smul_sum, smul_comm (η g)], hA]
  have h3 : ap d (ap (g1 g) x) = ap (g2 g) (ap d x) := by
    simp only [ap, ← matVec_mul, ← Matrix.map_mul, ← LinearMap.toMatrix'_comp,
      show d ∘ₗ g1 g = g2 g ∘ₗ d from LinearMap.ext (hg g)]
  have h4 : ev α (ap (g1 g) x) = Bundle.act g (ev α x) := by
    obtain ⟨h, hh⟩ := hom g
    funext i k
    simp only [ev_ap, hh, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [← ev_ap, hd]
    simp [ev]
  rw [h3, h4, hd]
  ext (i | a)
  · simp [w, ap, mvec]
  · exact congrFun₂ (he g) _ _

end ArtinSoluble.R.Divides.Stalk
