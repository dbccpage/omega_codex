import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Filtration

open MetricLattice

noncomputable section

namespace ValuedModule

variable {R S G ι κ : Type} [CommRing R] [CommRing S] [Monoid G] {N : ValuedModule R}
  [Fintype ι] [Fintype κ]

variable (N) in
structure Subquotient (n : ℕ) where
  carrier : N.SubspaceFamily
  isClosed : ∀ ι [Fintype ι], IsClosed (carrier ι)
  mapSup_infComap_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ carrier ι,
    ∀ B ∈ carrier κ, A.mapSup t B ∈ carrier κ ∧ A.infComap t B ∈ carrier ι
  [boundedOrder : ∀ ι [Fintype ι], BoundedOrder (carrier ι)]
  val_top : ∀ ι [Fintype ι], val (⊤ : carrier ι).1 - val (⊥ : carrier ι).1 = n * Fintype.card ι

attribute [instance] Subquotient.boundedOrder

namespace Subquotient

variable {n : ℕ} (𝒲 : N.Subquotient n)

def annihilator : Ideal R := .ofLinearComb
  {c | ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R),
    c • t ∈ (⊤ : 𝒲.carrier ι).1.hom (⊥ : 𝒲.carrier κ).1}
  ⟨0, by simp⟩ (by simp +contextual [add_smul, mul_smul, add_mem, Submodule.smul_mem])

local notation "π" => Ideal.Quotient.mk 𝒲.annihilator

section Congr

variable {𝒲} {A : 𝒲.carrier ι} {B : 𝒲.carrier κ} {t t' : Matrix κ ι R}

theorem sub_mem_hom (eq : t.map π = t'.map π) : t - t' ∈ A.1.hom B.1 := by
  classical
  rw [(t - t').matrix_eq_sum_single]
  refine Sub.hom_mono (le_top (a := A)) (bot_le (a := B)) (sum_mem fun j _ => sum_mem fun i _ => ?_)
  simpa using Ideal.Quotient.eq.1 (congrFun₂ eq j i) ι κ (.single j i 1)

theorem mem_hom_congr (eq : t.map π = t'.map π) : t ∈ N.hom A.1 B.1 ↔ t' ∈ N.hom A.1 B.1 := by
  simpa using add_mem_cancel_left (y := t') (mem_hom_iff_mapsTo_points.2 (sub_mem_hom eq))

end Congr

variable [NeZero n] (ℓ : S →+* R ⧸ 𝒲.annihilator)

local notation "lift" => fun c => Quotient.out (ℓ c)

attribute [local simp] Function.comp_def

def valuedModule : ValuedModule S where
  Obj ι _ := 𝒲.carrier ι
  hom A B := .ofLinearComb
    {t | t.map lift ∈ N.hom A.1 B.1} ⟨0, (mem_hom_congr (by simp)).2 (zero_mem _)⟩
    fun s hs t ht a b => (mem_hom_congr (by ext; simp)).2
      (add_mem (Submodule.smul_mem _ (lift a) hs) (Submodule.smul_mem _ (lift b) ht))
  mapSup A t B := ⟨_, (𝒲.mapSup_infComap_mem (t.map lift) _ A.2 _ B.2).1⟩
  infComap A t B := ⟨_, (𝒲.mapSup_infComap_mem (t.map lift) _ A.2 _ B.2).2⟩
  val {ι} _ A := (val A.1 - val (⊥ : 𝒲.carrier ι).1) / n
  nonempty _ _ := ⟨⊥⟩
  one_mem A := (mem_hom_congr (by simp)).2 (N.one_mem A.1)
  mul_mem hs ht := (mem_hom_congr (by simp)).2 (N.mul_mem hs ht)
  mem_mapSup := N.mem_mapSup.trans (and_congr_left' (mem_hom_congr (by simp)))
  mem_infComap := N.mem_infComap.trans (and_congr_right' (mem_hom_congr (by simp)))
  val_mono le := by
    gcongr
    exact N.val_mono ((mem_hom_congr (by simp)).1 le)
  modular A t B := by linear_combination val_mapSup_add_val_infComap A.1 (t.map lift) B.1 / n
  eq_of_val_le le ge := Subtype.ext (N.eq_of_val_le ((mem_hom_congr (by simp)).1 le)
    (by simpa [div_le_div_iff_of_pos_right, NeZero.pos] using! ge))

section Inclusion

variable {𝒲 ℓ} {A A' : (𝒲.valuedModule ℓ).Sub ι} {B : (𝒲.valuedModule ℓ).Sub κ}
  {t : Matrix κ ι S} {t' : Matrix κ ι R}

theorem val_coe (A : (𝒲.valuedModule ℓ).Sub ι) : val A.1 = n * val A + val (⊥ : 𝒲.carrier ι).1 :=
  eq_add_of_sub_eq (mul_div_cancel₀ _ (NeZero.ne (n : ℝ))).symm

theorem val_sub (A A' : (𝒲.valuedModule ℓ).Sub ι) : val A - val A' = (val A.1 - val A'.1) / n := by
  simp [val_coe, ← mul_sub, NeZero.ne]

theorem mem_hom_iff (eq : t.map ℓ = t'.map π) : t ∈ A.hom B ↔ t' ∈ A.1.hom B.1 := by
  simp only [Sub.hom, Submodule.copy_eq]
  exact mem_hom_congr (by simp [← eq])

theorem coe_le_coe : A.1 ≤ A'.1 ↔ A ≤ A' := by
  classical
  rw [← Sub.one_mem_hom_iff_le, ← Sub.one_mem_hom_iff_le, mem_hom_iff (t' := 1) (by simp)]

theorem coe_infComap (eq : t.map ℓ = t'.map π) : (A.infComap t B).1 = A.1.infComap t' B.1 :=
  Sub.infComap_eq_of_sub_mem_hom (sub_mem_hom (by simp [← eq]))

theorem coe_mapSup (eq : t.map ℓ = t'.map π) : (A.mapSup t B).1 = A.1.mapSup t' B.1 :=
  Sub.mapSup_eq_of_sub_mem_hom (sub_mem_hom (by simp [← eq]))

theorem dist_coe (A A' : (𝒲.valuedModule ℓ).Sub ι) : dist A.1 A'.1 = n * dist A A' := by
  have inf : (A ⊓ A').1 = A.1 ⊓ A'.1 := coe_infComap (by simp)
  simp only [dist_eq_val_add_sub, ← inf, val_coe]
  ring

end Inclusion

def rankModule [∀ ι [Fintype ι], CompleteSpace (N.Sub ι)] : RankModule S where
  toValuedModule := 𝒲.valuedModule ℓ
  boundedOrder ι _ :=
    { bot := (⊥ : 𝒲.carrier ι)
      top := (⊤ : 𝒲.carrier ι)
      bot_le _ := coe_le_coe.1 (bot_le (α := 𝒲.carrier ι))
      le_top _ := coe_le_coe.1 (le_top (α := 𝒲.carrier ι)) }
  completeSpace ι _ := by
    let f : (𝒲.valuedModule ℓ).Sub ι →ᵈ N.Sub ι := .mkOfDistEq (·.1) ⟨n, NeZero.ne _, dist_coe⟩
    exact (completeSpace_iff_isComplete_range (Dilation.isUniformInducing f)).2
      (Subtype.range_val.symm ▸ (𝒲.isClosed ι).isComplete)
  valuation_bot _ _ := div_eq_zero_iff.2 (.inl (sub_self _))
  val_top ι _ := div_eq_of_eq_mul (NeZero.ne _) ((𝒲.val_top ι).trans (mul_comm ..))

def action (a : N.Action G)
    (keeps : ∀ g ι [Fintype ι], ∀ A ∈ 𝒲.carrier ι, (a g).app A ∈ 𝒲.carrier ι) :
    (𝒲.valuedModule ℓ).Action G where
  toFun g :=
    { app A := ⟨_, keeps g _ _ A.2⟩
      app_infComap _ _ _ := Subtype.ext ((a g).app_infComap ..)
      val_sub A B := (val_sub ..).trans (by rw [Reduction.val_sub, val_sub]) }
  map_one' := Hom.ext fun _ _ _ => Subtype.ext (by simp)
  map_mul' _ _ := Hom.ext fun _ _ _ => Subtype.ext (by simp)

end Subquotient

end ValuedModule
