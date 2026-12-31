import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ApproximateIdentity.TestFunctions
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Filter Topology Set IsDedekindDomain
open scoped Classical RestrictedProduct
noncomputable section
namespace ArtinGaloisProofs.SmoothL2Approximation
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.BoundedMeasurableKey ArtinGaloisProofs.EigenfunctionModule₂

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def resT (T : Finset (RamanujanSelberg.Pl k)) (a : FiniteAdeleRing (𝓞 k) k) : FiniteAdeleRing (𝓞 k) k :=
  ⟨fun v => if v ∈ T then a v else 0, by
    rw [Filter.eventually_cofinite]
    refine T.finite_toSet.subset fun v hv => ?_
    by_contra h
    exact hv (by simp only [Finset.mem_coe] at h; simp [h])⟩

theorem resT_apply (T : Finset (RamanujanSelberg.Pl k)) (a : FiniteAdeleRing (𝓞 k) k) (v : RamanujanSelberg.Pl k) :
    resT T a v = if v ∈ T then a v else 0 := rfl

theorem resT_mul (T : Finset (RamanujanSelberg.Pl k)) (a b : FiniteAdeleRing (𝓞 k) k) :
    resT T (a * b) = resT T a * resT T b :=
  RestrictedProduct.ext _ _ fun v => by
    change (if v ∈ T then a v * b v else 0) = (if v ∈ T then a v else 0) * (if v ∈ T then b v else 0)
    split_ifs <;> simp

theorem resT_add (T : Finset (RamanujanSelberg.Pl k)) (a b : FiniteAdeleRing (𝓞 k) k) :
    resT T (a + b) = resT T a + resT T b :=
  RestrictedProduct.ext _ _ fun v => by
    change (if v ∈ T then a v + b v else 0) = (if v ∈ T then a v else 0) + (if v ∈ T then b v else 0)
    split_ifs <;> simp

theorem resT_zero (T : Finset (RamanujanSelberg.Pl k)) : resT T (0 : FiniteAdeleRing (𝓞 k) k) = 0 :=
  RestrictedProduct.ext _ _ fun v => by
    change (if v ∈ T then (0 : v.adicCompletion k) else 0) = 0
    split_ifs <;> rfl

def iT (T : Finset (RamanujanSelberg.Pl k)) : RamanujanSelberg.Ad k →ₙ+* RamanujanSelberg.Ad k where
  toFun a := (0, resT T a.2)
  map_mul' a b := Prod.ext (mul_zero _).symm (resT_mul T a.2 b.2)
  map_zero' := Prod.ext rfl (resT_zero T)
  map_add' a b := Prod.ext (add_zero _).symm (resT_add T a.2 b.2)

def truncateToPlaces (x : RamanujanSelberg.G k r) (T : Finset (RamanujanSelberg.Pl k)) : RamanujanSelberg.G k r := RamanujanSelberg.emb (iT T) x

theorem xT_val_fst_eq_ite (x : RamanujanSelberg.G k r) (T : Finset (RamanujanSelberg.Pl k)) (i j : Fin r) :
    ((truncateToPlaces x T).val i j).1 = if i = j then 1 else 0 := emb_fst (iT T) (fun _ => rfl) x i j

theorem component_truncateAtPlaces (x : RamanujanSelberg.G k r) (T : Finset (RamanujanSelberg.Pl k)) (v : RamanujanSelberg.Pl k) :
    cpt v (truncateToPlaces x T) = if v ∈ T then cpt v x else 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  unfold truncateToPlaces
  rw [emb_cpt (iT T) v (fun a => if v ∈ T then a.2 v else 0) (fun a => rfl) x i j]
  by_cases hv : v ∈ T
  · simp only [hv, if_true]
    rw [cpt_apply, ad_snd_sub, one_snd]
    split_ifs
    · change (1 : v.adicCompletion k) + ((x.val i j).2 v - 1) = (x.val i j).2 v
      ring
    · change (0 : v.adicCompletion k) + ((x.val i j).2 v - 0) = (x.val i j).2 v
      ring
  · simp only [hv, if_false]
    simp [Matrix.one_apply]

theorem G_ext {g h : RamanujanSelberg.G k r} (h1 : ∀ i j, (g.val i j).1 = (h.val i j).1) (h2 : ∀ v, cpt v g = cpt v h) : g = h := by
  ext i j : 2
  refine Prod.ext (h1 i j) (RestrictedProduct.ext _ _ fun v => ?_)
  have := congrArg (fun y : GL (Fin r) (v.adicCompletion k) => y.val i j) (h2 v)
  exact this

theorem xT_empty_eq_one (x : RamanujanSelberg.G k r) : truncateToPlaces x ∅ = 1 := by
  refine G_ext (fun i j => ?_) (fun v => ?_)
  · rw [xT_val_fst_eq_ite, Units.val_one, one_fst]
  · rw [component_truncateAtPlaces, map_one]; simp

theorem xT_insert_eq_mul_jFin (x : RamanujanSelberg.G k r) (T : Finset (RamanujanSelberg.Pl k)) (v : RamanujanSelberg.Pl k) (hv : v ∉ T) :
    truncateToPlaces x (insert v T) = truncateToPlaces x T * RamanujanSelberg.finitePlaceEmbedding v (cpt v x) := by
  refine G_ext (fun i j => ?_) (fun u => ?_)
  · rw [xT_val_fst_eq_ite, Units.val_mul, Matrix.mul_apply, ad_fst_sum]
    simp only [ad_fst_mul, xT_val_fst_eq_ite, jFin_fst]
    simp [Finset.sum_ite_eq']
  · rw [map_mul, component_truncateAtPlaces, component_truncateAtPlaces]
    by_cases hu : u = v
    · subst hu; rw [cpt_jFin_same]; simp [hv]
    · rw [cpt_jFin_ne v u hu, mul_one]
      simp [Finset.mem_insert, hu]

theorem inv_xT_eq_xT_inv (x : RamanujanSelberg.G k r) (T : Finset (RamanujanSelberg.Pl k)) : (truncateToPlaces x T)⁻¹ = truncateToPlaces x⁻¹ T := by
  unfold truncateToPlaces; rw [map_inv]

theorem resT_tendsto (z : FiniteAdeleRing (𝓞 k) k) (hz : ∀ v, z v ∈ v.adicCompletionIntegers k) :
    Tendsto (fun T : Finset (RamanujanSelberg.Pl k) => resT T z) atTop (𝓝 z) := by
  let Z : ∀ v : RamanujanSelberg.Pl k, (v.adicCompletionIntegers k : Set (v.adicCompletion k)) := fun v => ⟨z v, hz v⟩
  let ZT : Finset (RamanujanSelberg.Pl k) → ∀ v : RamanujanSelberg.Pl k, (v.adicCompletionIntegers k : Set (v.adicCompletion k)) :=
    fun T v => if v ∈ T then Z v else ⟨0, (v.adicCompletionIntegers k).zero_mem⟩
  have emb := RestrictedProduct.isEmbedding_structureMap (R := fun v : RamanujanSelberg.Pl k => v.adicCompletion k)
    (A := fun v => (v.adicCompletionIntegers k : Set (v.adicCompletion k))) (𝓕 := cofinite)
  have e1 : ∀ T, resT T z = RestrictedProduct.structureMap _ _ cofinite (ZT T) := fun T =>
    RestrictedProduct.ext _ _ fun v => by
      change (if v ∈ T then z v else 0) = ((ZT T v : v.adicCompletionIntegers k) : v.adicCompletion k)
      by_cases hv : v ∈ T <;> simp [ZT, Z, hv]
  have e2 : z = RestrictedProduct.structureMap _ _ cofinite Z := RestrictedProduct.ext _ _ fun v => rfl
  simp_rw [e1]
  rw [e2]
  refine (emb.continuous.tendsto Z).comp ?_
  refine tendsto_pi_nhds.2 fun v => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop {v}] with T hT
  simp [ZT, hT (Finset.mem_singleton_self v)]

theorem val_tendsto (y : RamanujanSelberg.G k r) (h1 : ∀ i j, (y.val i j).1 = if i = j then 1 else 0)
    (h2 : ∀ v, cpt v y ∈ RamanujanSelberg.KO v r) : Tendsto (fun T => (truncateToPlaces y T).val) atTop (𝓝 y.val) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have e : ∀ T, (truncateToPlaces y T).val i j = (1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j + iT T (y.val i j - (1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j) :=
    fun T => rfl
  simp_rw [e]
  have hz : ∀ v, (y.val i j - (1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).2 v ∈ v.adicCompletionIntegers k := by
    intro v
    rw [ad_snd_sub, one_snd]
    have := ((ArtinGaloisProofs.LevelConjugation₂.mem_integralGL_iff₄ v (cpt v y)).1 (h2 v)).1 i j
    rw [cpt_apply] at this
    show (y.val i j).2 v - (if i = j then (1 : FiniteAdeleRing (𝓞 k) k) else 0) v ∈ _
    refine (v.adicCompletionIntegers k).sub_mem this ?_
    split_ifs
    · exact (v.adicCompletionIntegers k).one_mem
    · exact (v.adicCompletionIntegers k).zero_mem
  have t2 := resT_tendsto _ hz
  set a := y.val i j - (1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j with ha_def
  have ha1 : a.1 = 0 := by rw [ha_def, ad_fst_sub, h1, one_fst, sub_self]
  have hlim : y.val i j = (1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j + a := by rw [ha_def]; abel
  rw [hlim]
  refine tendsto_const_nhds.add ?_
  have ha : a = ((0, a.2) : RamanujanSelberg.Ad k) := Prod.ext ha1 rfl
  have e3 : ∀ T, iT T a = ((0, resT T a.2) : RamanujanSelberg.Ad k) := fun T => rfl
  simp_rw [e3]
  rw [ha]
  exact tendsto_const_nhds.prodMk_nhds t2


theorem tendsto_xT_atTop (x : RamanujanSelberg.G k r) (h1 : ∀ i j, (x.val i j).1 = if i = j then 1 else 0)
    (h1' : ∀ i j, ((x⁻¹).val i j).1 = if i = j then 1 else 0) (h2 : ∀ v, cpt v x ∈ RamanujanSelberg.KO v r) :
    Tendsto (fun T => truncateToPlaces x T) atTop (𝓝 x) := by
  rw [Units.isEmbedding_embedProduct.tendsto_nhds_iff]
  have a := val_tendsto x h1 h2
  have b := val_tendsto x⁻¹ h1' fun v => by rw [map_inv]; exact (RamanujanSelberg.KO v r).inv_mem (h2 v)
  simp_rw [← inv_xT_eq_xT_inv] at b
  exact a.prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp b)

theorem stab {Sg : Finset (RamanujanSelberg.Pl k)} {w : RamanujanSelberg.G k r → ℂ} (hw : Continuous w)
    (hK : ∀ v ∉ Sg, ∀ y ∈ RamanujanSelberg.KO v r, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v y) = w g) (x : RamanujanSelberg.G k r)
    (h1 : ∀ i j, (x.val i j).1 = if i = j then 1 else 0) (h1' : ∀ i j, ((x⁻¹).val i j).1 = if i = j then 1 else 0)
    (h2 : ∀ v, cpt v x ∈ RamanujanSelberg.KO v r) (h3 : ∀ v ∈ Sg, cpt v x = 1) (g : RamanujanSelberg.G k r) : w (g * x) = w g := by
  have hT : ∀ T, w (g * truncateToPlaces x T) = w g := by
    intro T
    induction T using Finset.induction_on with
    | empty => rw [xT_empty_eq_one, mul_one]
    | insert v T hv ih =>
      rw [xT_insert_eq_mul_jFin x T v hv, ← mul_assoc]
      by_cases hvS : v ∈ Sg
      · rw [h3 v hvS, map_one, mul_one, ih]
      · rw [hK v hvS _ (h2 v), ih]
  have hc : Continuous fun y : RamanujanSelberg.G k r => w (g * y) := hw.comp (continuous_const.mul continuous_id)
  have t := (hc.tendsto x).comp (tendsto_xT_atTop x h1 h1' h2)
  simp only [Function.comp_def, hT] at t
  exact tendsto_nhds_unique t tendsto_const_nhds

theorem val_zero_of {v : RamanujanSelberg.Pl k} {γ x : WithZero (Multiplicative ℤ)} (hγ : γ < 1) (hx : ∀ n : ℕ, x ≤ γ ^ (n + 1)) :
    x = 0 := by
  by_contra h
  obtain ⟨n, hn⟩ := exists_pow_lt₀ hγ (Units.mk0 x h)
  have := (hx n).trans (pow_le_pow_right_of_le_one' hγ.le (Nat.le_succ n))
  exact absurd (this.trans_lt hn) (lt_irrefl _)

theorem exists_N0 (Sg : Finset (RamanujanSelberg.Pl k)) : ∃ N0 : ℕ, 0 < N0 ∧ ∀ v ∈ Sg, Valued.v (N0 : v.adicCompletion k) < 1 := by
  refine ⟨∏ v ∈ Sg, Ideal.absNorm v.asIdeal, Finset.prod_pos fun v _ => Nat.pos_of_ne_zero
    fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h), fun v hv => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun u : RamanujanSelberg.Pl k => Ideal.absNorm u.asIdeal) hv
  have hm : ((∏ u ∈ Sg, Ideal.absNorm u.asIdeal : ℕ) : 𝓞 k) ∈ v.asIdeal := by
    rw [hc, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  set N := (∏ u ∈ Sg, Ideal.absNorm u.asIdeal : ℕ)
  have e1 : (N : v.adicCompletion k) = ((N : k) : v.adicCompletion k) :=
    (map_natCast (algebraMap k (v.adicCompletion k)) N).symm
  rw [e1, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  have e3 : (N : k) = algebraMap (𝓞 k) k (N : 𝓞 k) := (map_natCast _ N).symm
  rw [e3]
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := k) v _).2 hm

end ArtinGaloisProofs.SmoothL2Approximation
