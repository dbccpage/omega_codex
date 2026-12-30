import Gln.Functoriality.SmallRank.HomologicalAlgebra.CohomologyTheories.ProjectiveModulesPID
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
section
open LocalLiftingRing CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting IsLocalRing NumberField
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UniformisedCompactification.GroupCohomologyBaseChange
open ArithmeticGroupCohomology
section nd
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem pow_l_step (hl : (l : OE E) ∈ maximalIdeal (OE E)) (k : ℕ) (x : OE E) (hx : x - 1 ∈ maximalIdeal (OE E)) :
    x ^ (l ^ k) - 1 ∈ maximalIdeal (OE E) ^ (k + 1) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    set w := x ^ (l ^ k) with hw
    have h1 : w - 1 ∈ maximalIdeal (OE E) := Ideal.pow_le_self (by omega) ih
    have h2 : ∑ i ∈ Finset.range l, w ^ i ∈ maximalIdeal (OE E) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      have h3 : Ideal.Quotient.mk (maximalIdeal (OE E)) w = 1 := by
        rw [← map_one (Ideal.Quotient.mk (maximalIdeal (OE E)))]
        exact Ideal.Quotient.eq.2 h1
      simp only [map_pow, h3, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have := Ideal.Quotient.eq_zero_iff_mem.2 hl
      simpa using this
    have h4 : x ^ (l ^ (k + 1)) - 1 = (∑ i ∈ Finset.range l, w ^ i) * (w - 1) := by
      rw [geom_sum_mul, hw, ← pow_mul, pow_succ]
    rw [h4, pow_succ' _ (k + 1)]
    exact Ideal.mul_mem_mul h2 ih

theorem noDiv_integers (fd : FiniteDimensional ℚ_[l] E) : ArithmeticGroupCohomology.Top.NoDiv (OE E) := by
  obtain ⟨hfin, -, hn, -, -, -, -⟩ := LocalLiftingRing.oEx l E fd
  haveI := hn
  haveI : Finite (rs E).range := hfin
  intro u hu
  have hl : (l : OE E) ∈ maximalIdeal (OE E) := mem_lam.2 norm_natCast_coefficientRing_lt_one
  set M := Nat.card ((rs E).range)ˣ with hMdef
  have hM : 0 < M := Nat.card_pos
  have h1 : ∀ v : (OE E)ˣ, (v : OE E) ^ M - 1 ∈ maximalIdeal (OE E) := fun v => by
    let y : ((rs E).range)ˣ := Units.map (rs E).rangeRestrict.toMonoidHom v
    have h2 : y ^ M = 1 := pow_card_eq_one'
    have h3 : rs E (v : OE E) ^ M = 1 := by
      have := congrArg (fun w : ((rs E).range)ˣ => ((w : (rs E).range) : kl l)) h2
      simpa [y] using this
    refine mem_lam.2 (residue_eq_zero_iff_norm_lt_one₃.1 ?_)
    rw [map_sub, map_pow, h3, map_one, sub_self]
  have h2 : ∀ k, (u : OE E) - 1 ∈ maximalIdeal (OE E) ^ (k + 1) := fun k => by
    obtain ⟨v, hv⟩ := hu (M * l ^ k) (Nat.mul_pos hM (pow_pos (Fact.out : l.Prime).pos _))
    have := pow_l_step hl k _ (h1 v)
    rw [← pow_mul] at this
    rw [hv]
    simpa using this
  have h3 : (u : OE E) - 1 ∈ ⨅ i, maximalIdeal (OE E) ^ i := Ideal.mem_iInf.2 fun i => by
    cases i with
    | zero => simp
    | succ i => exact h2 i
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (Ideal.IsPrime.ne_top inferInstance), Ideal.mem_bot, sub_eq_zero] at h3
  exact Units.ext h3

end nd
section ker
variable {S 𝒢 : Type} [CommRing S] [Group 𝒢] (L : Level S 𝒢)

def characterKernel : Subgroup 𝒢 := L.χ.ker.map L.K.subtype

theorem characterKernel_le : characterKernel L ≤ L.K := by
  rintro _ ⟨k, -, rfl⟩
  exact k.2

theorem characterKernel_triv : Triv L (characterKernel L) := by
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k.2, hk⟩

theorem characterKernel_subgroupOf : (characterKernel L).subgroupOf L.K = L.χ.ker := by
  ext k
  rw [Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨k', hk', e⟩
    have : k' = k := Subtype.ext e
    exact this ▸ hk'
  · intro hk
    exact ⟨k, hk, rfl⟩

theorem characterKernel_normal : ((characterKernel L).subgroupOf L.K).Normal := by
  rw [characterKernel_subgroupOf]
  infer_instance

theorem characterKernel_finiteIndex (h : L.χ.ker.FiniteIndex) : ((characterKernel L).subgroupOf L.K).FiniteIndex := by
  rw [characterKernel_subgroupOf]
  exact h

end ker
section lev
variable {F : Fld} [NumberField F] [IsCMField F] {A : Type} [CommRing A] {L : Level A (UUa F)}
  {V : Finset (TameTaylorWilesSystems.Pl F)}

theorem characterKernel_isLevel (h : OpenOff L V) : IsLevelUnitary (characterKernel L) := by
  obtain ⟨h1, J, hJ, -, h3⟩ := h
  refine ⟨(characterKernel_le L).trans h1, J, hJ, fun k hk => ?_⟩
  obtain ⟨hk', e⟩ := h3 k hk
  exact ⟨⟨k, hk'⟩, e, rfl⟩

theorem neat_kerK {Γ : Type} [Group Γ] {ι : Γ →* UUa F} (h : IsTorsionFreeLevel ι L.K) : IsTorsionFreeLevel ι (characterKernel L) :=
  fun g γ hg hγ => h g γ (characterKernel_le L hg) hγ

end lev
end UniformisedCompactification.GroupCohomologyBaseChange
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UniformisedCompactification.GroupCohomologyBaseChange
open ArithmeticGroupCohomology ArithmeticGroupCohomology.CupProductInjectivity₂
variable {O A T T₂ Γ 𝒢 : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing T] [Algebra A T] [CommRing T₂]
  [Algebra ℂ T₂] [Group Γ] [Group 𝒢] {L : Level A 𝒢} {K' : Subgroup 𝒢} {N : Type} [AddCommGroup N] [Module A N]
variable (σ : A →+* ℂ) (a : L.Act T) (a₂ : (L.mapCharacterComplex σ).Act T₂) (ι : Γ →* 𝒢)

theorem triv_mapCoefficients (hT : Triv L K') : Triv (L.mapCharacterComplex σ) K' := fun k hk => by
  obtain ⟨h, e⟩ := hT k hk
  refine ⟨h, ?_⟩
  show Units.map σ.toMonoidHom (L.χ ⟨k, h⟩) = 1
  rw [e, map_one]

instance mapC_fin [h : Fintype (L.K ⧸ K'.subgroupOf L.K)] :
    Fintype ((L.mapCharacterComplex σ).K ⧸ K'.subgroupOf (L.mapCharacterComplex σ).K) := h

def postcompSemilinear (c : N →+ ℂ) (hc : ∀ (s : A) v, c (s • v) = σ s * c v) : Fn a N →+ Fn a₂ ℂ :=
  AddMonoidHom.mk' (fun f => ⟨fun g => c (f.val g), fun k g => by
    have h1 : f.val (g * k.1) = (L.χ k).val • f.val g := f.2 k g
    show c (f.val (g * k.1)) = ((L.mapCharacterComplex σ).χ k).val * c (f.val g)
    rw [h1, hc]
    rfl⟩) fun f f' => Fn.ext (a := a₂) (N := ℂ) fun g => map_add c (f.val g) (f'.val g)

theorem eqv_post (c : N →+ ℂ) (hc : ∀ (s : A) v, c (s • v) = σ s * c v) :
    Eqv (coef a N ι) (coef a₂ ℂ ι) (postcompSemilinear σ a a₂ c hc) := fun _ _ => Fn.ext (a := a₂) (N := ℂ) fun _ => rfl

def cohomologyMapOfSemilinear (c : N →+ ℂ) (hc : ∀ (s : A) v, c (s • v) = σ s * c v) (n : ℕ) : coh a N ι n →+ coh a₂ ℂ ι n :=
  cm (eqv_post σ a a₂ ι c hc) n

theorem transl_semi (c : N →+ ℂ) (hc : ∀ (s : A) v, c (s • v) = σ s * c v) (x : MonoidAlgebra A 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    c (transl N x f g) = transl ℂ (MonoidAlgebra.mapRingHom 𝒢 σ x) (fun y => c (f y)) g := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h s => simp [transl_single, hc]

theorem phi_smul (c : N →+ ℂ) (hc : ∀ (s : A) v, c (s • v) = σ s * c v) (t : T) (t₂ : T₂)
    (h : a₂.op t₂ - MonoidAlgebra.mapRingHom 𝒢 σ (a.op t) ∈ (L.mapCharacterComplex σ).ideal) (n : ℕ) (x : coh a N ι n) :
    cohomologyMapOfSemilinear σ a a₂ ι c hc n (t • x) = t₂ • cohomologyMapOfSemilinear σ a a₂ ι c hc n x :=
  cm_smul _ n _ _ (fun (f : Fn a N) => Fn.ext (a := a₂) (N := ℂ) fun g => by
    have h1 : (t₂ • postcompSemilinear σ a a₂ c hc f).val = transl ℂ (a₂.op t₂) (postcompSemilinear σ a a₂ c hc f).val :=
      Fn.smul_val ℂ a₂ t₂ _
    have h2 := Level.Act.congr (L := L.mapCharacterComplex σ) ℂ h (postcompSemilinear σ a a₂ c hc f).2
    have h3 : (t • f).val = transl N (a.op t) f.val := Fn.smul_val N a t f
    refine Eq.trans ?_ (congrFun (h1.trans h2) g).symm
    show c ((t • f).val g) = _
    rw [h3]
    exact transl_semi σ c hc _ _ g) x

section ideal
variable {𝔫 : Ideal A} {d : ℕ} (b : Module.Basis (Fin d) O 𝔫) (τ : O →+* ℂ) (hσ : σ.comp (algebraMap O A) = τ)

variable (𝔫) in
def cs : 𝔫 →+ ℂ := AddMonoidHom.mk' (fun v : 𝔫 => σ (v : A)) fun x y => map_add σ (x : A) (y : A)

theorem cs_smul (s : A) (v : 𝔫) : cs σ 𝔫 (s • v) = σ s * cs σ 𝔫 v := map_mul σ s v

include hσ in
theorem coefficientMap_basisMap_apply (j : Fin d) (o : O) : cs σ 𝔫 (ef b j o) = σ ((b j : 𝔫) : A) * τ o := by
  have h1 : cs σ 𝔫 (ef b j o) = σ (o • ((b j : 𝔫) : A)) := rfl
  rw [h1, Algebra.smul_def, map_mul, ← hσ, mul_comm]
  rfl

include hσ in
theorem cs_sum (v : 𝔫) : cs σ 𝔫 v = ∑ j, σ ((b j : 𝔫) : A) * τ (cf b j v) := by
  conv_lhs => rw [← sum_ef_cf b v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => coefficientMap_basisMap_apply σ b τ hσ j _

variable (K') in
def tC (n : ℕ) : coh (Level.triv O K').scalarHeckeAction O ι n →+ coh (Level.triv ℂ K').scalarHeckeAction ℂ ι n :=
  restrictCohomology (R := ℂ) (Level.triv O K').scalarHeckeAction ι (triv_self O K') τ.toAddMonoidHom n

def rC (hT : Triv L K') (n : ℕ) : coh a₂ ℂ ι n →+ coh (Level.triv ℂ K').scalarHeckeAction ℂ ι n :=
  restrictCohomology (R := ℂ) a₂ ι (triv_mapCoefficients σ hT) (AddMonoidHom.id ℂ) n

def complexAverageCohomology [Fintype (L.K ⧸ K'.subgroupOf L.K)] (hT : Triv L K') (n : ℕ) :
    coh (Level.triv ℂ K').scalarHeckeAction ℂ ι n →+ coh a₂ ℂ ι n :=
  averageCohomology (R := ℂ) a₂ ι (triv_mapCoefficients σ hT) (AddMonoidHom.id ℂ) n

theorem scal_val (t : ℂ) (w : (coef (Level.triv ℂ K').scalarHeckeAction ℂ ι).V) (g : 𝒢) :
    Fn.val (a := (Level.triv ℂ K').scalarHeckeAction) (N := ℂ) (t • w) g = t * Fn.val (a := (Level.triv ℂ K').scalarHeckeAction) (N := ℂ) w g :=
  alg_val (Level.triv ℂ K').scalarHeckeAction t w g

include hσ in
theorem res_phi (hT : Triv L K') (n : ℕ) (x : coh a 𝔫 ι n) :
    rC σ a₂ ι hT n (cohomologyMapOfSemilinear σ a a₂ ι (cs σ 𝔫) (cs_smul σ) n x) =
      ∑ j, σ ((b j : 𝔫) : A) • tC K' ι τ n (restrictCohomology (R := O) a ι hT (cf b j) n x) := by
  let cj : Fin d → (𝔫 →+ ℂ) := fun j => (AddMonoidHom.mulLeft (σ ((b j : 𝔫) : A))).comp (τ.toAddMonoidHom.comp (cf b j))
  have hτ := eqv_res (R := ℂ) (Level.triv O K').scalarHeckeAction ι (triv_self O K') τ.toAddMonoidHom
  have A1 : rC σ a₂ ι hT n (cohomologyMapOfSemilinear σ a a₂ ι (cs σ 𝔫) (cs_smul σ) n x) =
      cm (eqv_res (R := ℂ) a ι hT (cs σ 𝔫)) n x :=
    (cm_comp _ _ n (eqv_comp (eqv_post σ a a₂ ι _ _) (eqv_res (R := ℂ) a₂ ι (triv_mapCoefficients σ hT) (AddMonoidHom.id ℂ))) x).trans
      (cm_congr _ _ (fun (f : Fn a 𝔫) => Fn.ext (a := (Level.triv ℂ K').scalarHeckeAction) (N := ℂ) fun g => rfl) n x)
  have A2 : ∀ j, σ ((b j : 𝔫) : A) • tC K' ι τ n (restrictCohomology (R := O) a ι hT (cf b j) n x) =
      cm (eqv_res (R := ℂ) a ι hT (cj j)) n x := fun j => by
    have h1 : tC K' ι τ n (restrictCohomology (R := O) a ι hT (cf b j) n x) =
        cm (eqv_comp (eqv_res (R := O) a ι hT (cf b j)) hτ) n x := cm_comp _ _ n _ x
    rw [h1]
    exact (cm_lin _ _ (σ ((b j : 𝔫) : A)) (fun (f : Fn a 𝔫) => Fn.ext (a := (Level.triv ℂ K').scalarHeckeAction) (N := ℂ) fun g =>
      by
        refine Eq.trans ?_ (scal_val ι _ _ g).symm
        rfl) n x).symm
  rw [A1]
  simp only [A2]
  refine cm_sum Finset.univ _ _ (fun (f : Fn a 𝔫) => Fn.ext (a := (Level.triv ℂ K').scalarHeckeAction) (N := ℂ) fun g => ?_) n x
  have h2 := map_sum (StratumEmbeddingCup.evalAt (Level.triv ℂ K').scalarHeckeAction ℂ g)
    (fun j => restrictFunctions (R := ℂ) a hT (cj j) f) Finset.univ
  refine Eq.trans ?_ h2.symm
  exact cs_sum σ b τ hσ _

include hσ in
theorem phi_avg [Fintype (L.K ⧸ K'.subgroupOf L.K)] (hT : Triv L K') (j : Fin d) (n : ℕ)
    (u : coh (Level.triv O K').scalarHeckeAction O ι n) :
    cohomologyMapOfSemilinear σ a a₂ ι (cs σ 𝔫) (cs_smul σ) n (averageCohomology a ι hT (ef b j) n u) =
      complexAverageCohomology σ a₂ ι hT n (σ ((b j : 𝔫) : A) • tC K' ι τ n u) := by
  let tj : O →+ ℂ := (AddMonoidHom.mulLeft (σ ((b j : 𝔫) : A))).comp τ.toAddMonoidHom
  have hτ := eqv_res (R := ℂ) (Level.triv O K').scalarHeckeAction ι (triv_self O K') τ.toAddMonoidHom
  have ht := eqv_res (R := ℂ) (Level.triv O K').scalarHeckeAction ι (triv_self O K') tj
  have B1 : σ ((b j : 𝔫) : A) • tC K' ι τ n u = cm ht n u :=
    (cm_lin hτ ht (σ ((b j : 𝔫) : A)) (fun (f : Fn (Level.triv O K').scalarHeckeAction O) =>
      Fn.ext (a := (Level.triv ℂ K').scalarHeckeAction) (N := ℂ) fun g => by
        refine Eq.trans ?_ (scal_val ι _ _ g).symm
        rfl) n u).symm
  rw [B1]
  have hP := eqv_avg (R := ℂ) a₂ ι (triv_mapCoefficients σ hT) (AddMonoidHom.id ℂ)
  refine (cm_comp (eqv_avg a ι hT (ef b j)) (eqv_post σ a a₂ ι _ _) n (eqv_comp (eqv_avg a ι hT (ef b j))
    (eqv_post σ a a₂ ι _ _)) u).trans (Eq.trans ?_ (cm_comp ht hP n (eqv_comp ht hP) u).symm)
  refine cm_congr _ _ (fun (f : Fn (Level.triv O K').scalarHeckeAction O) => Fn.ext (a := a₂) (N := ℂ) fun g => ?_) n u
  show cs σ 𝔫 (∑ q : L.K ⧸ K'.subgroupOf L.K, (L.χ q.out)⁻¹.val • ef b j (f.val (g * q.out.1))) =
    ∑ q : L.K ⧸ K'.subgroupOf L.K, σ ((L.χ q.out)⁻¹.val) * (σ ((b j : 𝔫) : A) * τ (f.val (g * q.out.1)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [cs_smul, coefficientMap_basisMap_apply σ b τ hσ]

theorem p_r [Fintype (L.K ⧸ K'.subgroupOf L.K)] (hT : Triv L K') (n : ℕ) (y : coh a₂ ℂ ι n) :
    complexAverageCohomology σ a₂ ι hT n (rC σ a₂ ι hT n y) = Fintype.card (L.K ⧸ K'.subgroupOf L.K) • y := by
  have h := sum_avg_res (R := ℂ) a₂ ι (Finset.univ : Finset Unit) (triv_mapCoefficients σ hT) (fun _ => AddMonoidHom.id ℂ)
    (fun _ => AddMonoidHom.id ℂ) (by simp) n y
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  exact h

theorem p_smul [Fintype (L.K ⧸ K'.subgroupOf L.K)] (hT : Triv L K') (n : ℕ) (c : ℂ)
    (v : coh (Level.triv ℂ K').scalarHeckeAction ℂ ι n) :
    complexAverageCohomology σ a₂ ι hT n (c • v) = algebraMap ℂ T₂ c • complexAverageCohomology σ a₂ ι hT n v :=
  averageCohomology_smul a₂ ι (triv_mapCoefficients σ hT) _ c c (fun _ => rfl) n v

theorem r_smul [Fintype (L.K ⧸ K'.subgroupOf L.K)] (hT : Triv L K') (n : ℕ) (c : ℂ) (y : coh a₂ ℂ ι n) :
    rC σ a₂ ι hT n (algebraMap ℂ T₂ c • y) = c • rC σ a₂ ι hT n y :=
  restrictCohomology_smul a₂ ι (triv_mapCoefficients σ hT) _ c c (fun _ => rfl) n y

end ideal
end UniformisedCompactification.GroupCohomologyBaseChange
end
end
section
open CategoryTheory groupCohomology LocalLiftingRing CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UniformisedCompactification.GroupCohomologyBaseChange
open ArithmeticGroupCohomology ArithmeticGroupCohomology.CupProductInjectivity₂
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {A T T₂ Γ 𝒢 : Type} [CommRing A] [Algebra (OE E) A] [CommRing T] [Algebra A T]
  [Algebra (OE E) T] [IsScalarTower (OE E) A T] [CommRing T₂] [Algebra ℂ T₂] [Group Γ] [Group 𝒢] {L : Level A 𝒢}
  {K' : Subgroup 𝒢} {𝔫 : Ideal A} {d : ℕ} (b : Module.Basis (Fin d) (OE E) 𝔫) (ι : Γ →* 𝒢) (a : L.Act T)
  (hT : Triv L K') [Fintype (L.K ⧸ K'.subgroupOf L.K)]

structure UniversalCoefficientData (K' : Subgroup 𝒢) (ι : Γ →* 𝒢) (τ : OE E →+* ℂ) (n : ℕ) : Prop where
  span : ∀ y : coh (Level.triv ℂ K').scalarHeckeAction ℂ ι n, y ∈ Submodule.span ℂ (Set.range (tC K' ι τ n))
  kern : ∀ x, tC K' ι τ n x = 0 → ∃ o : OE E, o ≠ 0 ∧ o • x = 0
  pair : ∀ (r : ℕ) (x : Fin r → coh (Level.triv (OE E) K').scalarHeckeAction (OE E) ι n) (c : Fin r → ℂ),
    ∑ i, c i • tC K' ι τ n (x i) = 0 → ∀ lam : coh (Level.triv (OE E) K').scalarHeckeAction (OE E) ι n →ₗ[OE E] OE E,
      ∑ i, c i * τ (lam (x i)) = 0

theorem card_ne : Fintype.card (L.K ⧸ K'.subgroupOf L.K) ≠ 0 := Fintype.card_ne_zero

theorem basis_val (σ : A →+* ℂ) (hf : Finite (A ⧸ 𝔫)) : ∃ j, σ ((b j : 𝔫) : A) ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  have h0 : Nat.card (A ⧸ 𝔫) ≠ 0 := Nat.card_pos.ne'
  have h1 : ((Nat.card (A ⧸ 𝔫) : ℕ) : A) ∈ 𝔫 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← nsmul_one]
    exact card_nsmul_eq_zero'
  have h2 := cs_sum σ b (σ.comp (algebraMap _ A)) rfl ⟨_, h1⟩
  simp only [hc, zero_mul, Finset.sum_const_zero] at h2
  have h3 : ((Nat.card (A ⧸ 𝔫) : ℕ) : ℂ) = 0 := by
    have : σ ((Nat.card (A ⧸ 𝔫) : ℕ) : A) = 0 := h2
    simpa using this
  exact h0 (Nat.cast_eq_zero.1 h3)

include b hT in
theorem span_phi (σ : A →+* ℂ) (a₂ : (L.mapCharacterComplex σ).Act T₂) (n : ℕ) (hf : Finite (A ⧸ 𝔫))
    (hD : UniversalCoefficientData K' ι (σ.comp (algebraMap (OE E) A)) n) (y : coh a₂ ℂ ι n) :
    y ∈ Submodule.span T₂ (Set.range (cohomologyMapOfSemilinear σ a a₂ ι (cs σ 𝔫) (cs_smul σ) n)) := by
  obtain ⟨j, hj⟩ := basis_val b σ hf
  set τ := σ.comp (algebraMap (OE E) A) with hτ
  set W := Submodule.span T₂ (Set.range (cohomologyMapOfSemilinear σ a a₂ ι (cs σ 𝔫) (cs_smul σ) n)) with hW
  have h1 : ∀ w, complexAverageCohomology σ a₂ ι hT n w ∈ W := fun w => by
    induction hD.span w using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, rfl⟩ := hw
      have h2 := phi_avg σ a a₂ ι b τ hτ.symm hT j n u
      have h3 : tC K' ι τ n u = (σ ((b j : 𝔫) : A))⁻¹ • σ ((b j : 𝔫) : A) • tC K' ι τ n u := by
        rw [smul_smul, inv_mul_cancel₀ hj, one_smul]
      rw [h3, p_smul, ← h2]
      exact W.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
    | zero => rw [map_zero]; exact W.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul c x _ hx => rw [p_smul]; exact W.smul_mem _ hx
  have h2 := h1 (rC σ a₂ ι hT n y)
  rw [p_r] at h2
  have hm : (Fintype.card (L.K ⧸ K'.subgroupOf L.K) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 card_ne
  have h3 : algebraMap ℂ T₂ ((Fintype.card (L.K ⧸ K'.subgroupOf L.K) : ℂ))⁻¹ •
      Fintype.card (L.K ⧸ K'.subgroupOf L.K) • y = y := by
    rw [← Nat.cast_smul_eq_nsmul T₂, smul_smul, ← map_natCast (algebraMap ℂ T₂), ← map_mul, inv_mul_cancel₀ hm,
      map_one, one_smul]
  rw [← h3]
  exact W.smul_mem _ h2

theorem res_o (j : Fin d) (n : ℕ) (o : OE E) (x : coh a 𝔫 ι n) :
    restrictCohomology (R := OE E) a ι hT (cf b j) n (algebraMap (OE E) T o • x) = o • restrictCohomology (R := OE E) a ι hT (cf b j) n x := by
  rw [IsScalarTower.algebraMap_apply (OE E) A T]
  exact restrictCohomology_smul a ι hT _ _ _ (basisCoordinate_smul b j o) n _

theorem avg_o (j : Fin d) (n : ℕ) (o : OE E) (u : coh (Level.triv (OE E) K').scalarHeckeAction (OE E) ι n) :
    averageCohomology a ι hT (ef b j) n (o • u) = algebraMap (OE E) T o • averageCohomology a ι hT (ef b j) n u := by
  rw [IsScalarTower.algebraMap_apply (OE E) A T]
  exact averageCohomology_smul a ι hT _ _ _ (basisInclusion_smul b j o) n _

theorem sum_average_restrict_eq (n : ℕ) (x : coh a 𝔫 ι n) :
    ∑ j, averageCohomology a ι hT (ef b j) n (restrictCohomology (R := OE E) a ι hT (cf b j) n x) =
      Fintype.card (L.K ⧸ K'.subgroupOf L.K) • x :=
  sum_avg_res (R := OE E) a ι Finset.univ hT (ef b) (cf b) (sum_ef_cf b) n x

theorem coord_zero [Module.Finite (OE E) A] [Module.Free (OE E) A] [IsReduced A] [IsPrincipalIdealRing (OE E)] (τ : OE E →+* ℂ)
    (a₂ : ∀ σ : A →+* ℂ, (L.mapCharacterComplex σ).Act T₂) (n : ℕ) (x : coh a 𝔫 ι n)
    (h : ∀ σ : A →+* ℂ, σ.comp (algebraMap (OE E) A) = τ → cohomologyMapOfSemilinear σ a (a₂ σ) ι (cs σ 𝔫) (cs_smul σ) n x = 0) (j : Fin d) :
    tC K' ι τ n (restrictCohomology (R := OE E) a ι hT (cf b j) n x) = 0 :=
  sep_vec τ (tau_inj τ) (fun j => ((b j : 𝔫) : A)) (linearIndependent_ideal_basis 𝔫 b)
    (fun j => tC K' ι τ n (restrictCohomology (R := OE E) a ι hT (cf b j) n x)) (fun σ hσ => by
      rw [← res_phi σ a (a₂ σ) ι b τ hσ hT n x, h σ hσ, map_zero]) j

include b hT in
theorem ker_phi [Module.Finite (OE E) A] [Module.Free (OE E) A] [IsReduced A] [IsPrincipalIdealRing (OE E)] (τ : OE E →+* ℂ)
    (a₂ : ∀ σ : A →+* ℂ, (L.mapCharacterComplex σ).Act T₂) (n : ℕ) (hD : UniversalCoefficientData K' ι τ n) (x : coh a 𝔫 ι n)
    (h : ∀ σ : A →+* ℂ, cohomologyMapOfSemilinear σ a (a₂ σ) ι (cs σ 𝔫) (cs_smul σ) n x = 0) :
    ∃ o : OE E, o ≠ 0 ∧ algebraMap (OE E) T o • x = 0 := by
  have h1 := fun j => hD.kern _ (coord_zero b ι a hT τ a₂ n x (fun σ _ => h σ) j)
  choose o ho ho' using h1
  refine ⟨(Fintype.card (L.K ⧸ K'.subgroupOf L.K) : OE E) * ∏ j, o j,
    mul_ne_zero (Nat.cast_ne_zero.2 card_ne) (Finset.prod_ne_zero_iff.2 fun j _ => ho j), ?_⟩
  have h2 : ∀ j, (∏ j, o j) • restrictCohomology (R := OE E) a ι hT (cf b j) n x = 0 := fun j => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem o (Finset.mem_univ j)
    rw [hc, mul_comm, mul_smul, ho', smul_zero]
  have h3 := sum_average_restrict_eq b ι a hT n (algebraMap (OE E) T (∏ j, o j) • x)
  simp only [res_o, h2, map_zero, Finset.sum_const_zero] at h3
  rw [map_mul, map_natCast, mul_smul, Nat.cast_smul_eq_nsmul]
  exact h3.symm

include b hT in
theorem pair_phi [Module.Finite (OE E) A] [Module.Free (OE E) A] [IsReduced A] [IsPrincipalIdealRing (OE E)] (τ : OE E →+* ℂ)
    (a₂ : ∀ σ : A →+* ℂ, (L.mapCharacterComplex σ).Act T₂) (n : ℕ) (hD : UniversalCoefficientData K' ι τ n) (r : ℕ) (x : Fin r → coh a 𝔫 ι n) (c : Fin r → ℂ)
    (h : ∀ σ : A →+* ℂ, σ.comp (algebraMap (OE E) A) = τ →
      ∑ i, algebraMap ℂ T₂ (c i) • cohomologyMapOfSemilinear σ a (a₂ σ) ι (cs σ 𝔫) (cs_smul σ) n (x i) = 0)
    (lam : RestrictScalars (OE E) T (coh a 𝔫 ι n) →ₗ[OE E] OE E) : ∑ i, c i * τ (lam (x i)) = 0 := by
  have h1 : ∀ j, ∑ i, c i • tC K' ι τ n (restrictCohomology (R := OE E) a ι hT (cf b j) n (x i)) = 0 :=
    sep_vec τ (tau_inj τ) (fun j => ((b j : 𝔫) : A)) (linearIndependent_ideal_basis 𝔫 b)
      (fun j => ∑ i, c i • tC K' ι τ n (restrictCohomology (R := OE E) a ι hT (cf b j) n (x i))) (fun σ hσ => by
        have h2 := congrArg (rC σ (a₂ σ) ι hT n) (h σ hσ)
        rw [map_sum, map_zero] at h2
        simp only [r_smul, res_phi σ a (a₂ σ) ι b τ hσ hT n, Finset.smul_sum] at h2
        rw [Finset.sum_comm] at h2
        simp only [Finset.smul_sum]
        refine Eq.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_) h2
        exact smul_comm _ _ _)
  let lj : Fin d → (coh (Level.triv (OE E) K').scalarHeckeAction (OE E) ι n →ₗ[OE E] OE E) := fun j =>
    { toFun := fun u => lam (averageCohomology a ι hT (ef b j) n u)
      map_add' := fun u v => by
        rw [map_add]
        exact lam.map_add _ _
      map_smul' := fun o u => by
        rw [avg_o]
        exact lam.map_smul o _ }
  have h2 := fun j => hD.pair r (fun i => restrictCohomology (R := OE E) a ι hT (cf b j) n (x i)) c (h1 j) (lj j)
  have h3 : ∑ i, c i * τ (∑ j, lj j (restrictCohomology (R := OE E) a ι hT (cf b j) n (x i))) = 0 := by
    simp only [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => h2 j
  have h4 : ∀ i, ∑ j, lj j (restrictCohomology (R := OE E) a ι hT (cf b j) n (x i)) =
      Fintype.card (L.K ⧸ K'.subgroupOf L.K) • lam (x i) := fun i => by
    have h5 := congrArg lam (sum_average_restrict_eq b ι a hT n (x i))
    refine Eq.trans ?_ (h5.trans (map_nsmul lam _ _))
    exact (map_sum lam _ _).symm
  simp only [h4, nsmul_eq_mul] at h3
  have hm : (Fintype.card (L.K ⧸ K'.subgroupOf L.K) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 card_ne
  have h6 : (Fintype.card (L.K ⧸ K'.subgroupOf L.K) : ℂ) * ∑ i, c i * τ (lam (x i)) = 0 := by
    rw [Finset.mul_sum, ← h3]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_mul, map_natCast]
      ring
  exact (mul_eq_zero.1 h6).resolve_left hm

end UniformisedCompactification.GroupCohomologyBaseChange
end
end
section
open CategoryTheory groupCohomology LocalLiftingRing CharactersWithLocalConditions IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open TensorProductLifting
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UniformisedCompactification.GroupCohomologyBaseChange
open ArithmeticGroupCohomology ArithmeticGroupCohomology.CupProductInjectivity₂

theorem universal_coefficient_of_geometric_level {l : ℕ} [Fact l.Prime] (hU : UniversalCoefficientsDvr) {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) {Γ 𝒢 : Type} [Group Γ]
    [Group 𝒢] (ι : Γ →* 𝒢) (K' : Subgroup 𝒢) (n : ℕ)
    (hh : ∀ r, Module.Finite (OE E) (groupHomology (Rep.ofMulAction (OE E) Γ (ArithmeticGroupCohomology.Top.Cos ι K')) r)) (τ : OE E →+* ℂ) :
    Module.Finite (OE E) (coh (Level.triv (OE E) K').scalarHeckeAction (OE E) ι n) ∧ UniversalCoefficientData K' ι τ n := by
  obtain ⟨hfin, Φ, hs, hsp, hk, hi, hz⟩ := hU l E Γ 𝒢 ι K' n τ fd (tau_inj τ) (fun r _ => hh r)
  have e : ∀ x, Φ x = tC K' ι τ n x := fun x => by
    obtain ⟨z, rfl⟩ := pi_surj _ n x
    obtain ⟨z', h1, h2⟩ := hz z
    rw [h1]
    refine (cm_eq (eqv_res (R := ℂ) (Level.triv (OE E) K').scalarHeckeAction ι (triv_self (OE E) K') τ.toAddMonoidHom) n z z'
      fun γ => ?_).symm
    exact Fn.ext (a := (Level.triv ℂ K').scalarHeckeAction) (N := ℂ) fun g => h2 γ g
  have e' : (⇑Φ) = ⇑(tC K' ι τ n) := funext e
  refine ⟨hfin, ⟨fun y => ?_, fun x hx => hk x (by rw [e, hx]), fun r x c h => hi r x c (by simpa only [e] using h)⟩⟩
  have := hsp y
  rwa [e'] at this

theorem baseChU (hT : ArithmeticGroupCohomology.Top.TopFinH) (hG : GeometryUnitary) (hU : UniversalCoefficientsDvr) (hL : LevDesc) : UnitaryCohomologyBaseChange := by
  intro l _ F _ _ E A I _ _ L a V 𝔫 n aσ fd hUn hFL hred hoff hyp454 hfi hfq hc
  obtain ⟨-, hAf, hAfr⟩ := hFL
  haveI : IsPrincipalIdealRing (OE E) := isPrincipalIdealRing_padic_integers_ext fd
  haveI : IsNoetherianRing (OE E) := noethO fd
  obtain ⟨d, ⟨b⟩⟩ := ideal_basis (O := OE E) 𝔫
  set K' := characterKernel L with hK'
  have hTr : Triv L K' := characterKernel_triv L
  have hnm := characterKernel_normal L
  have hfin := characterKernel_finiteIndex L hfi
  haveI := hfin
  letI : Fintype (L.K ⧸ K'.subgroupOf L.K) := Fintype.ofFinite _
  obtain ⟨X, -⟩ := hG F K' hUn (characterKernel_isLevel hoff) (neat_kerK hyp454)
  have hh : ∀ r, Module.Finite (OE E) (groupHomology (Rep.ofMulAction (OE E) _ (ArithmeticGroupCohomology.Top.Cos (unitaryRationalToAdelic F) K')) r) :=
    fun r => (hT _ _ (unitaryRationalToAdelic F) K' _ X (OE E) (noDiv_integers fd) r).1
  obtain ⟨τ₀, -⟩ := exists_tau (E := E)
  have hD := fun (τ : OE E →+* ℂ) (j : ℕ) => universal_coefficient_of_geometric_level hU fd (unitaryRationalToAdelic F) K' j hh τ
  set μ := Fintype.card (L.K ⧸ K'.subgroupOf L.K) with hμ
  have hμ0 : μ ≠ 0 := card_ne
  have hq : ∀ j, Finite (coh a (QuotientBySmul A 𝔫 μ) (unitaryRationalToAdelic F) j) := fin_lev hL a (unitaryRationalToAdelic F) hTr (characterKernel_le L) hnm hfin _ fun j =>
    fin_A b (unitaryRationalToAdelic F) μ j (finite_cohomology_triv_quotientBySmul (unitaryRationalToAdelic F) μ hμ0 (finite_integers_quotient_span fd μ hμ0) (fun i => (hD τ₀ i).1) j)
  refine ⟨fin_main b a (unitaryRationalToAdelic F) hTr n (hD τ₀ n).1 (tors_finite a (unitaryRationalToAdelic F) (mul_inj b hμ0) n hq),
    fun σ => cohomologyMapOfSemilinear σ a (aσ σ) (unitaryRationalToAdelic F) (cs σ 𝔫) (cs_smul σ) n, fun σ t x => ?_, fun σ x => ?_, fun x h => ?_,
    fun τ r x c h lam => ?_⟩
  · exact phi_smul σ a (aσ σ) (unitaryRationalToAdelic F) _ _ t (MvPolynomial.map σ t) (hc σ t) n x
  · exact span_phi b (unitaryRationalToAdelic F) a hTr σ (aσ σ) n hfq (hD _ n).2 x
  · exact ker_phi b (unitaryRationalToAdelic F) a hTr τ₀ aσ n (hD τ₀ n).2 x h
  · exact pair_phi b (unitaryRationalToAdelic F) a hTr τ aσ n (hD τ n).2 r x c h lam

end UniformisedCompactification.GroupCohomologyBaseChange
end
end
