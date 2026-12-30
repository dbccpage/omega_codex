import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ApproximateIdentity.AdelicCoordinates
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.StableLattice
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Filter Topology Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AdelicApproximationCoords
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.BoundedMeasurableKey ArtinGalois.AutomorphicAnalyticInputs

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem v_nat_le_one (v : RamanujanSelberg.Pl k) (L : ℕ) : Valued.v ((L : ℕ) : v.adicCompletion k) ≤ 1 :=
  (natCast_mem (v.adicCompletionIntegers k) L : _)

theorem int_le_one {v : RamanujanSelberg.Pl k} {x : GL (Fin r) (v.adicCompletion k)} (hx : x ∈ RamanujanSelberg.KO v r) (i j : Fin r) :
    Valued.v (x.val i j) ≤ 1 ∧ Valued.v ((x⁻¹).val i j) ≤ 1 := by
  obtain ⟨h1, h2⟩ := (ArtinGaloisProofs.HeckeLevelConjugation.mem_integralGL_iff_entries₂ v r).1 hx
  exact ⟨(IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (h1 i j),
    (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (h2 i j)⟩

variable (r) in
def CSv (v : RamanujanSelberg.Pl k) (L : ℕ) : Subgroup (GL (Fin r) (v.adicCompletion k)) where
  carrier := {x | x ∈ RamanujanSelberg.KO v r ∧ ∀ i j, Valued.v ((x.val - 1) i j) ≤ Valued.v ((L : ℕ) : v.adicCompletion k)}
  one_mem' := ⟨(RamanujanSelberg.KO v r).one_mem, fun i j => by simp⟩
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨(RamanujanSelberg.KO v r).mul_mem hx hy, fun i j => ?_⟩
    have e : (x * y).val - 1 = (x.val - 1) * (y.val - 1) + (x.val - 1) + (y.val - 1) := by
      rw [Units.val_mul]; noncomm_ring
    rw [e, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sum_le _ fun l _ => ?_) (hx' i j)) (hy' i j)
    rw [Valuation.map_mul]
    calc Valued.v ((x.val - 1) i l) * Valued.v ((y.val - 1) l j)
        ≤ Valued.v ((L : ℕ) : v.adicCompletion k) * 1 := mul_le_mul' (hx' i l) ((hy' l j).trans (v_nat_le_one v L))
      _ = _ := mul_one _
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    refine ⟨(RamanujanSelberg.KO v r).inv_mem hx, fun i j => ?_⟩
    have e : (x⁻¹).val - 1 = -((x⁻¹).val * (x.val - 1)) := by
      rw [mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]; abel
    rw [e, Matrix.neg_apply, Valuation.map_neg, Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [Valuation.map_mul]
    calc Valued.v ((x⁻¹).val i l) * Valued.v ((x.val - 1) l j)
        ≤ 1 * Valued.v ((L : ℕ) : v.adicCompletion k) := mul_le_mul' (int_le_one hx i l).2 (hx' l j)
      _ = _ := one_mul _

variable (r) in
def LocalLevelSubgroup₅ (Sg : Finset (RamanujanSelberg.Pl k)) (L : ℕ) (v : RamanujanSelberg.Pl k) : Subgroup (GL (Fin r) (v.adicCompletion k)) :=
  if v ∈ Sg then CSv r v L else RamanujanSelberg.KO v r

variable (r) in
def AdelicLevelSubgroup (Sg : Finset (RamanujanSelberg.Pl k)) (L : ℕ) : Subgroup (RamanujanSelberg.G k r) := ⨅ v, (LocalLevelSubgroup₅ r Sg L v).comap (cpt (N := r) v)

theorem mem_adelicLevelSubgroup₂ {Sg : Finset (RamanujanSelberg.Pl k)} {L : ℕ} {y : RamanujanSelberg.G k r} : y ∈ AdelicLevelSubgroup r Sg L ↔ ∀ v, cpt v y ∈ LocalLevelSubgroup₅ r Sg L v := by
  simp [AdelicLevelSubgroup, Subgroup.mem_iInf]

def ιf (v : RamanujanSelberg.Pl k) (y : v.adicCompletion k) : RamanujanSelberg.Ad k :=
  (0, RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v y)

theorem ιf_self (v : RamanujanSelberg.Pl k) (y : v.adicCompletion k) : (ιf v y).2 v = y :=
  RestrictedProduct.single_eq_same (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v y

theorem ιf_ne {v w : RamanujanSelberg.Pl k} (h : w ≠ v) (y : v.adicCompletion k) : (ιf v y).2 w = 0 :=
  RestrictedProduct.single_eq_of_ne (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) y h

theorem ad_snd_add (a b : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k) : (a + b).2 w = a.2 w + b.2 w := rfl
theorem ad_snd_one (w : RamanujanSelberg.Pl k) : (1 : RamanujanSelberg.Ad k).2 w = 1 := rfl
theorem ad_snd_zero (w : RamanujanSelberg.Pl k) : (0 : RamanujanSelberg.Ad k).2 w = 0 := rfl

theorem jFin_val (v : RamanujanSelberg.Pl k) (x : GL (Fin r) (v.adicCompletion k)) (i j : Fin r) :
    (RamanujanSelberg.finitePlaceEmbedding v x).val i j = (1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j + ιf v ((x.val - 1) i j) := rfl

theorem cpt_val (w : RamanujanSelberg.Pl k) (y : RamanujanSelberg.G k r) (i j : Fin r) : (cpt w y).val i j = (y.val i j).2 w := rfl

theorem cpt_jFin_self (v : RamanujanSelberg.Pl k) (x : GL (Fin r) (v.adicCompletion k)) : cpt v (RamanujanSelberg.finitePlaceEmbedding v x) = x := by
  ext i j
  rw [cpt_val, jFin_val]
  rw [ad_snd_add, ιf_self]
  by_cases hij : i = j
  · subst hij; simp [Matrix.one_apply, ad_snd_one]
  · simp [Matrix.one_apply, hij, ad_snd_zero]

theorem cpt_jFin_ne {v w : RamanujanSelberg.Pl k} (h : w ≠ v) (x : GL (Fin r) (v.adicCompletion k)) : cpt w (RamanujanSelberg.finitePlaceEmbedding v x) = 1 := by
  ext i j
  rw [cpt_val, jFin_val]
  rw [ad_snd_add, ιf_ne h, add_zero]
  by_cases hij : i = j
  · subst hij; simp [Matrix.one_apply, ad_snd_one]
  · simp [Matrix.one_apply, hij, ad_snd_zero]

variable (r) in
def pI : RamanujanSelberg.G k r →* GL (Fin r) (InfiniteAdeleRing k) :=
  Matrix.GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing k) (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k))

theorem infinitePart_eq_one_iff {u : RamanujanSelberg.G k r} : pI r u = 1 ↔ ∀ i j, (u.val i j).1 = if i = j then 1 else 0 := by
  constructor
  · intro h i j
    have : (u.val i j).1 = (1 : Matrix (Fin r) (Fin r) (InfiniteAdeleRing k)) i j :=
      congrArg (fun x : GL (Fin r) (InfiniteAdeleRing k) => x.val i j) h
    rw [this, Matrix.one_apply]
  · intro h
    ext i j
    show (u.val i j).1 = (1 : Matrix (Fin r) (Fin r) (InfiniteAdeleRing k)) i j
    rw [h i j, Matrix.one_apply]

theorem infinitePart_finiteEmbedding (v : RamanujanSelberg.Pl k) (x : GL (Fin r) (v.adicCompletion k)) : pI r (RamanujanSelberg.finitePlaceEmbedding v x) = 1 := by
  ext i j
  show ((RamanujanSelberg.finitePlaceEmbedding v x).val i j).1 = (1 : Matrix (Fin r) (Fin r) (InfiniteAdeleRing k)) i j
  rw [jFin_val]
  show ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).1 + 0 = _
  rw [add_zero]
  by_cases hij : i = j
  · subst hij; simp [Matrix.one_apply]; rfl
  · simp [Matrix.one_apply, hij]; rfl

theorem jFin_mem {Sg : Finset (RamanujanSelberg.Pl k)} {L : ℕ} {v : RamanujanSelberg.Pl k} (hv : v ∉ Sg) {x : GL (Fin r) (v.adicCompletion k)}
    (hx : x ∈ RamanujanSelberg.KO v r) : RamanujanSelberg.finitePlaceEmbedding v x ∈ AdelicLevelSubgroup r Sg L := by
  rw [mem_adelicLevelSubgroup₂]
  intro w
  by_cases h : w = v
  · subst h
    rw [cpt_jFin_self]
    simp only [LocalLevelSubgroup₅, hv, if_false]
    exact hx
  · rw [cpt_jFin_ne h]
    exact one_mem _

theorem lev_mem {Sg : Finset (RamanujanSelberg.Pl k)} {L : ℕ} {u : RamanujanSelberg.G k r}
    (h2 : ∀ v, cpt v u ∈ RamanujanSelberg.KO v r ∧ ∀ i j, Valued.v (((cpt v u).val - 1) i j) ≤ Valued.v ((L : ℕ) : v.adicCompletion k)) :
    u ∈ AdelicLevelSubgroup r Sg L := by
  rw [mem_adelicLevelSubgroup₂]
  intro v
  unfold LocalLevelSubgroup₅
  split_ifs
  · exact h2 v
  · exact (h2 v).1

theorem fin_div (L : ℕ) (hL : 0 < L) : {v : RamanujanSelberg.Pl k | Valued.v ((L : ℕ) : v.adicCompletion k) < 1}.Finite := by
  refine (IsDedekindDomain.HeightOneSpectrum.Support.finite (𝓞 k) ((L : k)⁻¹)).subset fun v hv => ?_
  simp only [Set.mem_ofPred_eq] at hv ⊢
  have e : Valued.v ((L : ℕ) : v.adicCompletion k) = v.valuation k (L : k) := by
    have := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := k) (v := v) (L : 𝓞 k)
    simpa using this
  rw [e] at hv
  have hL0 : (L : k) ≠ 0 := by exact_mod_cast hL.ne'
  show 1 < v.valuation k ((L : k)⁻¹)
  rw [map_inv₀]
  exact one_lt_inv_iff₀.2 ⟨by simpa using (Valuation.pos_iff _).2 hL0, hv⟩

theorem mem_KO_of_mem_Uv {Sg : Finset (RamanujanSelberg.Pl k)} {L : ℕ} {v : RamanujanSelberg.Pl k} {x : GL (Fin r) (v.adicCompletion k)}
    (hx : x ∈ LocalLevelSubgroup₅ r Sg L v) : x ∈ RamanujanSelberg.KO v r := by
  unfold LocalLevelSubgroup₅ at hx
  split_ifs at hx
  · exact hx.1
  · exact hx

theorem prod_peel {w : RamanujanSelberg.G k r → ℂ} (f : RamanujanSelberg.Pl k → RamanujanSelberg.G k r) :
    ∀ (l : List (RamanujanSelberg.Pl k)), (∀ v ∈ l, ∀ x, w (x * f v) = w x) → ∀ x, w (x * (l.map f).prod) = w x := by
  intro l
  induction l with
  | nil => intro _ x; simp
  | cons a l ih =>
    intro hf x
    rw [List.map_cons, List.prod_cons, ← mul_assoc, ih (fun v hv => hf v (List.mem_cons_of_mem a hv)),
      hf a List.mem_cons_self]

theorem cpt_prod (u : RamanujanSelberg.G k r) (v : RamanujanSelberg.Pl k) :
    ∀ l : List (RamanujanSelberg.Pl k), l.Nodup →
      cpt v ((l.map fun v' => RamanujanSelberg.finitePlaceEmbedding v' (cpt v' u)).prod) = if v ∈ l then cpt v u else 1 := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro hl
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, map_mul, ih hl.2]
    by_cases h : v = a
    · subst h
      rw [cpt_jFin_self]
      simp [hl.1]
    · rw [cpt_jFin_ne h]
      simp [h]

theorem infinitePart_prod_finiteEmbedding (u : RamanujanSelberg.G k r) : ∀ l : List (RamanujanSelberg.Pl k), pI r ((l.map fun v' => RamanujanSelberg.finitePlaceEmbedding v' (cpt v' u)).prod) = 1 := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, map_mul, ih, infinitePart_finiteEmbedding, one_mul]

theorem invariant_of_mem_adelicLevelSubgroup {Sg : Finset (RamanujanSelberg.Pl k)} {L : ℕ} (hL : 0 < L) {w : RamanujanSelberg.G k r → ℂ} (hlev : Lev L w)
    (hko : ∀ v ∉ Sg, ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v x) = w g) {u : RamanujanSelberg.G k r} (hu : u ∈ AdelicLevelSubgroup r Sg L)
    (ha : pI r u = 1) (g : RamanujanSelberg.G k r) : w (g * u) = w g := by
  rw [mem_adelicLevelSubgroup₂] at hu
  set T : Finset (RamanujanSelberg.Pl k) := (fin_div (k := k) L hL).toFinset.filter (· ∉ Sg) with hT
  set l := T.toList with hl
  set J := (l.map fun v' => RamanujanSelberg.finitePlaceEmbedding v' (cpt v' u)).prod with hJ
  have hA : ∀ x, w (x * J) = w x := by
    refine prod_peel (w := w) (fun v' => RamanujanSelberg.finitePlaceEmbedding v' (cpt v' u)) l (fun v hv x => ?_)
    have hvT : v ∈ T := (Finset.mem_toList).1 hv
    have hvS : v ∉ Sg := (Finset.mem_filter.1 hvT).2
    exact hko v hvS _ (mem_KO_of_mem_Uv (hu v)) x
  have hB : ∀ v, cpt v J = if v ∈ T then cpt v u else 1 := fun v => by
    rw [hJ, cpt_prod u v l (Finset.nodup_toList T)]
    simp [hl, Finset.mem_toList]
  have hC : pI r J = 1 := infinitePart_prod_finiteEmbedding u l
  set u' := u * J⁻¹ with hu'd
  have hu' : pI r u' = 1 := by rw [hu'd, map_mul, map_inv, ha, hC]; simp
  have key : w (g * u') = w g := by
    refine hlev u' (infinitePart_eq_one_iff.1 hu') (fun v => ?_) g
    have hc : cpt v u' = cpt v u * (cpt v J)⁻¹ := by rw [hu'd, map_mul, map_inv]
    rw [hc, hB v]
    by_cases hvT : v ∈ T
    · simp only [hvT, if_true, mul_inv_cancel]
      exact ⟨one_mem _, fun i j => by simp⟩
    · simp only [hvT, if_false, inv_one, mul_one]
      by_cases hvS : v ∈ Sg
      · have := hu v
        simp only [LocalLevelSubgroup₅, hvS, if_true] at this
        exact this
      · have hx := hu v
        simp only [LocalLevelSubgroup₅, hvS, if_false] at hx
        refine ⟨hx, fun i j => ?_⟩
        have hL1 : Valued.v ((L : ℕ) : v.adicCompletion k) = 1 := by
          refine le_antisymm (v_nat_le_one v L) (not_lt.1 fun hlt => hvT ?_)
          rw [hT, Finset.mem_filter, Set.Finite.mem_toFinset]
          exact ⟨hlt, hvS⟩
        rw [hL1, Matrix.sub_apply]
        refine Valuation.map_sub_le _ (int_le_one hx i j).1 ?_
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  calc w (g * u) = w (g * u' * J) := by rw [hu'd, mul_assoc g, inv_mul_cancel_right]
    _ = w (g * u') := hA _
    _ = w g := key

end ArtinGaloisProofs.AdelicApproximationCoords
