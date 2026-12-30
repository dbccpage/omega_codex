import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FormalDisc.Measures
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace Dv
open ArtinSoluble Iwasawa IsLocalRing ArtinAllFields.CyclicPatchedModules
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O O' : Type} [CommRing O] [CA.IsCNL O] [PComplete p O] [CommRing O'] [CA.IsCNL O'] [PComplete p O']
  {ρ : MatRep F.G (Fin n) O} {χ : F.G →* Oˣ} {α β : F.G → ZMod p} {P : Prop}

@[simp] theorem toG_out (g : ClassGroupModTorsion S) : toG S g.out = g := Function.surjInv_eq _ g

theorem exists_hom {H : Type} [Group H] (ψ : F.G →* H) (h : ∀ g, toG S g = 1 → ψ g = 1) : ∃ φ : ClassGroupModTorsion S →* H, ∀ g : ClassGroupModTorsion S, ψ g.out = φ g :=
  ⟨.mk' (ψ ·.out) fun a b => by simpa only [map_div, div_eq_one, map_mul] using h ((a * b).out / (a.out * b.out)) (by simp), fun _ => rfl⟩

variable (S α) in
structure Cls : Prop where
  mul : ∀ g h, α (g * h) = α g + α h
  level : ∀ g, toG S g = 1 → α g = 0

variable (S α) in
abbrev Lc : Prop := IsLocallyConstant fun g : ClassGroupModTorsion S => α g.out

theorem lc_one : Lc S 1 := .const 1

theorem Cls.hom (h : Cls S α) : ∃ φ : ClassGroupModTorsion S →* Multiplicative (ZMod p), α = fun g => (φ (toG S g)).toAdd :=
  (exists_hom (.mk' (Multiplicative.ofAdd ∘ α) h.1) h.2).imp fun φ e => funext fun g => by
    rw [← e]; show _ = α _
    simpa [h.2 (g / (toG S g).out) (by simp)] using h.1 (g / (toG S g).out) (toG S g).out

theorem Cls.out (h : Cls S α) (a b : ClassGroupModTorsion S) : α (a * b).out = α a.out + α b.out := by obtain ⟨φ, rfl⟩ := h.hom; simp

theorem Cls.lc (h : Cls S α) : Lc S α := by
  obtain ⟨φ, rfl⟩ := h.hom
  refine (IsLocallyConstant.iff_exists_open _).2 fun g => ⟨_, (IsFiniteZpModule.isOpen_range_pow (G := ClassGroupModTorsion S) 1).preimage (continuous_div_right' g), ⟨1, by simp⟩, fun x ⟨y, e⟩ => ?_⟩
  simp [← eq_div_iff_mul_eq'.1 e]

theorem cls_σ : Cls S F.σ := ⟨S.σ_mem.1, fun g h => by
  obtain ⟨c, hc, -, -, z, -⟩ := F.exists_cyc
  obtain ⟨f, e⟩ := S.mem_homs_iff.1 (hc S)
  obtain ⟨m, -, q⟩ := F.q_spec
  have : F.dε g = 0 := by simpa [(z g).1 (by rw [e, (f.isOfFinOrder (toG_eq_one_iff.1 h)).eq_one']; rfl), q, (Fact.out : p.Prime).ne_zero] using F.ε_eq g
  simp [Fld.σ, this]⟩

theorem cls_kum_of_large (l : S.Large) {a} (h : a ∈ S.U₀) : Cls S (S.kummerClass a) := ⟨(BaseChange₃.isKummer_kummerClass_of_hypU (BaseChange₃.hypU_of_full l.1) h.1).1.1, fun g e => h.2 g (toG_eq_one_iff.1 e)⟩

theorem Cls.exists_kummer_eq (h : Cls S α) (l : S.Large) : ∃ a ∈ S.U₀, S.kummerClass a = α := by
  obtain ⟨φ, e⟩ := h.hom
  obtain ⟨a, m, k⟩ := BaseChange₃.kummerClass_surjective_of_hypU (BaseChange₃.hypU_of_full l.1) (S.mem_homs_iff.2 ⟨φ.comp (ClassGroupModTorsion.mk S).1, congrFun e⟩)
  exact ⟨a, ⟨m, fun g t => k ▸ h.2 g (toG_eq_one_iff.2 t)⟩, k⟩

variable (S) in
theorem exists_ind : ∃ α, Cls S α ∧ ∀ c : ZMod p, α ≠ c • F.σ := by
  obtain ⟨r, le, e, -⟩ := exists_coords S
  obtain ⟨i, j, ne⟩ := Fin.nontrivial_iff_two_le.2 le
  by_contra! h
  choose c h using fun i => h (fun g => ((e (toG S g)).toAdd i).toZMod) ⟨by simp, by simp +contextual⟩
  have a (k l) := congrFun (h k) (e.symm (.ofAdd (Pi.single l 1))).out
  simp only [toG_out, e.apply_symm_apply, toAdd_ofAdd, Pi.smul_apply, smul_eq_mul] at a
  rcases mul_eq_zero.1 ((a i j).symm.trans (by simp [ne])) with z | z
  exacts [by simpa [z] using a i i, by simpa [z] using a j j]

variable (S O α) in
def cs (g : ClassGroupModTorsion S) : O := (α g.out).val

theorem Lc.letter (h : Lc S α) : IsLetter (cs S O α) := by
  unfold cs
  simpa only [LocallyConstant.coe_mk, Function.comp_apply, Int.cast_natCast] using (letter_int (O := O) ⟨_, h.comp fun a => (a.val : ℤ)⟩).1

theorem cs_one : cs S O 1 = 1 := funext fun _ => by simp only [cs, Pi.one_apply, ZMod.val_one, Nat.cast_one]

theorem der_eq (μ : Iwasawa O (ClassGroupModTorsion S)) : der χ μ α = integ μ (cs S O α * fun g : ClassGroupModTorsion S => (χ⁻¹ g.out : O)) := rfl

variable (χ α P) in
def Case (μ : Iwasawa O (ClassGroupModTorsion S)) : Prop := der χ μ 1 = 0 → der χ μ α ≠ 0 ∧
  (der χ μ F.σ = 0 → P ∧ ∃ β, Cls S β ∧ der χ μ α * der χ μ (F.σ * β) ≠ der χ μ β * der χ μ (F.σ * α))

variable (pair : IsPair S ρ χ) {μ ν : Iwasawa O (ClassGroupModTorsion S)}
include pair

theorem charP : CharP O p := (CharP.charP_iff_prime_eq_zero Fact.out).2 pair.char

theorem letter_der (h : Lc S α) : IsLetter (cs S O α * fun g : ClassGroupModTorsion S => (χ⁻¹ g.out : O)) := by
  obtain ⟨φ, e⟩ := exists_hom (S := S) χ⁻¹ fun g h => by simp [pair.level g h]
  simp only [e]
  exact h.letter.mul (CyclicPatchedModules.LetterLinearForms.of_adicCont (.of_sub_one_mem (by simp [pair.char]) fun g => by simpa [← e] using pair.small g.out⁻¹))

theorem der_mul {r : ℕ} (a b : Fin r → F.G → ZMod p) (h : Lc S α) (l : ∀ i, Lc S (a i) ∧ Lc S (b i)) (e : ∀ g k : ClassGroupModTorsion S, α (g * k).out = ∑ i, b i g.out * a i k.out) :
    der χ (μ * ν) α = ∑ i, der χ μ (a i) * der χ ν (b i) := by
  have := charP pair
  obtain ⟨φ, k⟩ := exists_hom χ pair.level
  refine integ_mul μ _ _ (letter_der pair h) (fun i => letter_der pair (l i).1) (fun i => letter_der pair (l i).2) (fun x y => ?_) ν
  simp only [cs, Pi.mul_apply, e, ZMod.natCast_val, ← ZMod.castHom_apply (h := dvd_rfl) (R := O), map_sum, Finset.sum_mul, MonoidHom.inv_apply, k, map_mul, mul_inv, Units.val_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem exists_case (l : S.Large) {𝒰} (h : Simple S ρ χ 𝒰) : ∃ a ∈ S.U₀, (∀ c : ZMod p, S.kummerClass a ≠ c • F.σ) ∧ Case χ (S.kummerClass a) (a ∈ 𝒰) (xi S ρ) := by
  have := charP pair
  obtain ⟨α, c, ind⟩ := exists_ind S
  obtain ⟨a, m, rfl⟩ := c.exists_kummer_eq l
  obtain z | z := ne_or_eq (der χ (xi S ρ) 1) 0
  · exact ⟨a, m, ind, (absurd · z)⟩
  by_cases s : der χ (xi S ρ) F.σ = 0
  · obtain ⟨a, m, ne, b, mb, d⟩ := (h.resolve_left (· z)).resolve_left (· s)
    refine ⟨a, m.1, fun c e => ne ?_, fun _ => ⟨ne, fun _ => ⟨m.2, _, cls_kum_of_large l mb, d⟩⟩⟩
    refine .trans (congrArg (integ _) (funext fun g => ?_)) (((letter_der pair cls_σ.lc).integ_smul _ c.cast).trans (mul_eq_zero_of_right _ s))
    simp [e, cs, mul_assoc]
  obtain z | z := ne_or_eq (der χ (xi S ρ) (S.kummerClass a)) 0
  · exact ⟨a, m, ind, fun _ => ⟨z, (absurd · s)⟩⟩
  obtain ⟨b, m, e⟩ := Cls.exists_kummer_eq (α := S.kummerClass a + F.σ) ⟨by simp [c.1, S.σ_mem.1, add_add_add_comm], fun g h => by simp [c.2 g h, cls_σ.2 g h]⟩ l
  refine ⟨b, m, fun c k => ind (c - 1) (by simp [sub_smul, ← k, e]), fun _ => ⟨?_, (absurd · s)⟩⟩
  rwa [e, der_eq, show cs S O (S.kummerClass a + F.σ) = cs S O (S.kummerClass a) + cs S O F.σ from funext (by simp [cs]), add_mul,
    (letter_der pair c.lc).integ_add _ (letter_der pair cls_σ.lc), ← der_eq, z, zero_add]

theorem Case.assoc [IsDomain O] (h : Case χ α P μ) (c : Cls S α) (e : Associated μ ν) : Case χ α P ν ∧ (der χ ν 1 = 0 → der χ μ 1 = 0) := by
  obtain ⟨u, rfl⟩ := e
  have d₀ (μ ν : Iwasawa O (ClassGroupModTorsion S)) : der χ (μ * ν) 1 = der χ μ 1 * der χ ν 1 := (der_mul pair ![1] ![1] lc_one (by simp [lc_one]) (by simp)).trans (by simp)
  have ne : der χ u.1 1 ≠ 0 := let ⟨e, _, k, _⟩ := pair.exists_eval le_rfl; k _ ▸ (u.isUnit.map e).ne_zero
  have z₀ : der χ (μ * u.1) 1 = 0 → der χ μ 1 = 0 := by simp [d₀, ne]
  refine ⟨fun z => ?_, z₀⟩
  replace z := z₀ z
  have d₁ {α} (c : Cls S α) : der χ (μ * u.1) α = der χ μ α * der χ u.1 1 :=
    (der_mul pair ![1, α] ![α, 1] c.lc (by simp [lc_one, c.lc]) (by simp [c.out])).trans (by simp [z])
  refine ⟨by simp [d₁ c, ne, (h z).1], fun s => ?_⟩
  replace s : der χ μ F.σ = 0 := by simpa [d₁ cls_σ, ne] using s
  have d₂ {α} (c : Cls S α) : der χ (μ * u.1) (F.σ * α) = der χ μ α * der χ u.1 F.σ + der χ μ (F.σ * α) * der χ u.1 1 :=
    have l : Lc S (F.σ * α) := cls_σ.lc.mul c.lc
    (der_mul pair ![1, F.σ, α, F.σ * α] ![F.σ * α, α, F.σ, 1] l (by simp [Fin.forall_fin_succ, lc_one, c.lc, l, cls_σ.lc])
      (by simp [c.out, cls_σ.out, Fin.sum_univ_four]; intros; ring)).trans (by simp [z, s, Fin.sum_univ_four])
  obtain ⟨m, β, b, d⟩ := (h z).2 s
  refine ⟨m, β, b, fun e => d (mul_right_cancel₀ (mul_ne_zero ne ne) ?_)⟩
  rw [d₁ c, d₁ b, d₂ c, d₂ b] at e
  linear_combination e

variable {j : O →+* O'} [IsLocalHom j] (inj : Function.Injective j)
include inj

theorem Case.map (h : Case χ α P μ) (c : Cls S α) : Case ((Units.map j.toMonoidHom).comp χ) α P (mapCoeff _ j μ) := by
  have k {α} (l : Lc S α) : der ((Units.map j.toMonoidHom).comp χ) (mapCoeff _ j μ) α = j (der χ μ α) :=
    .trans (congrArg (integ _) (funext (by simp [cs, -ZMod.natCast_val]))) ((letter_der pair l).integ_map μ j)
  have k' {α} (c : Cls S α) := k (α := F.σ * α) (cls_σ.lc.mul c.lc)
  simp only [Case, k lc_one, k c.lc, k cls_σ.lc, ne_eq, map_eq_zero_iff j inj]
  exact fun z => ⟨(h z).1, fun s => let ⟨m, β, b, d⟩ := (h z).2 s; ⟨m, β, b, by rwa [k b.lc, k' b, k' c, ← map_mul, ← map_mul, inj.eq_iff]⟩⟩

omit pair in
theorem euler_map (g) : (ρ.map j g).charpoly.eval ((Units.map j.toMonoidHom).comp χ g : O') ≠ 0 ↔ (ρ g).charpoly.eval (χ g : O) ≠ 0 := by
  simp [Matrix.charpoly_map, map_eq_zero_iff j inj]

omit pair in
theorem good_map (T) : IsGood S T (ρ.map j) ((Units.map j.toMonoidHom).comp χ) ↔ IsGood S T ρ χ := by
  constructor <;> exact fun h => ⟨h.1, by simpa only [euler_map inj] using h.2⟩

theorem pair_map : IsPair S (ρ.map j) ((Units.map j.toMonoidHom).comp χ) where
  char := by simpa using congrArg j pair.char
  rep := pair.rep.localHom j
  unip g := (pair.unip g).map (ResidueField.map j).mapMatrix |> (congrArg IsNilpotent (by ext; simp [Matrix.one_apply])).mp
  small g h := pair.small g (.of_map j _ (by simpa using h))
  level g h := by simp [pair.level g h]
  free := by simpa only [euler_map inj] using pair.free

omit pair in
theorem reg_map [IsDomain O] [IsDomain O'] {g} (h : IsReg S ρ χ g) : IsReg S (ρ.map j) ((Units.map j.toMonoidHom).comp χ) g := by
  refine ⟨h.1, h.2, ?_, (euler_map inj g).2 h.ne⟩
  refine (congrArg Polynomial.Separable ?_).mp (h.sep.map (f := IsFractionRing.lift (g := (algebraMap O' (FractionRing O')).comp j) ((IsFractionRing.injective O' _).comp inj)))
  ext; simp [Matrix.charpoly_map]

end Dv

end ArtinAllFields.EF.BlockStep₂
