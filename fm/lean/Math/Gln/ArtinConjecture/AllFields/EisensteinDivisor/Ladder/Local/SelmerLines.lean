import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.SelmerAtPoints
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
noncomputable section
namespace ArtinAllFields.EisensteinLadder.Lo
open ArtinSoluble Gal Iwasawa IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A κ κ' : Type} [CommRing A] [Field κ] [Algebra A κ] {s : Bool}

variable (S A s) in
structure IsSel (ψ c : F.G → κ) : Prop where
  mul : ∀ g h, c (g * h) = c g + ψ g * c h
  cont : IsCont A c
  unr : ∀ g ∈ inertiaOff F.G S.set, c g = 0
  split : ∀ v ∈ S.primes, up v = s → ∃ x, ∀ g ∈ Dec v, c g = ψ g * x - x

variable {ψ c : F.G → κ} {ρ : MatRep F.G Unit κ}

theorem lin_unit (e : ∀ g, ρ g () () = ψ g) (g : F.G) (x : Unit → κ) (u) : ρ.lin g x u = ψ g * x () := by
  rw [MatRep.lin_apply, ← e]; simp [Matrix.mulVec, dotProduct]

theorem IsSel.cocycle (h : IsSel S A s ψ c) (e : ∀ g, ρ g () () = ψ g) : (fun g _ => c g) ∈ ρ.cocycles A S.set :=
  ⟨fun a b => funext fun u => by rw [Pi.add_apply, lin_unit e, h.mul], .pi fun _ => h.cont, fun g hg => funext fun _ => h.unr g hg⟩

theorem up_prime (w : Place p) : up (F.prime w) = true ↔ w ∈ E.P := by
  have st := (E.isPrimeSet_P F.le).stable
  simp only [up, decide_eq_true_eq, ← F.mover_smul]
  exact ⟨fun h => by simpa using st _ (inv_mem (F.mover_mem w)) _ h, st _ (F.mover_mem w) _⟩

theorem IsSel.triv (h : IsSel S A s ψ c) (e : ∀ g, ρ g () () = ψ g) {Z : Set (Place p)} (hZ : ∀ w ∈ Z, w ∈ S ∧ (w ∈ E.P ↔ s = true)) :
    (fun g _ => c g) ∈ trivialOn ρ.lin Z := fun w hw => by
  obtain ⟨x, hx⟩ := h.split (F.prime w) (S.prime_mem_primes.2 (hZ w hw).1) (Bool.eq_iff_iff.2 ((up_prime w).trans (hZ w hw).2))
  have ψm : ∀ a b, ψ (a * b) = ψ a * ψ b := fun a b => by simp [← e, Matrix.mul_apply]
  let m : F.G := ⟨_, F.mover_mem w⟩
  refine ⟨fun _ => ψ m⁻¹ * x - c m⁻¹, fun g hg => funext fun u => ?_⟩
  have h1 := hx (m * g * m⁻¹) (Fld.Lev.mover_conj_mem.2 ⟨hg, g.2⟩).1
  have h2 := h.mul m⁻¹ (m * g * m⁻¹)
  have h3 := ψm m⁻¹ (m * g * m⁻¹)
  rw [show m⁻¹ * (m * g * m⁻¹) = g * m⁻¹ by group] at h2 h3
  rw [h.mul g, h1] at h2
  rw [ψm g] at h3
  rw [Pi.sub_apply, lin_unit e]
  linear_combination h2 - x * h3

theorem line_of_finrank [CA.IsCNL A] (hρ : ρ.IsRep A S.set) (e : ∀ g, ρ g () () = ψ g) {Z : Set (Place p)}
    (hZ : ∀ w ∈ Z, w ∈ S ∧ (w ∈ E.P ↔ s = true)) (h : finrank κ (ρ.SelmerClasses A S.set Z) ≤ 1) {Q : Prop}
    (h0 : Q → finrank κ (ρ.SelmerClasses A S.set Z) = 0) :
    ∃ c₀ : F.G → κ, (Q → c₀ = 0) ∧ ∀ c, IsSel S A s ψ c → ∃ a x, ∀ g, c g = a * c₀ g + x * (ψ g - 1) := by
  have : FiniteDimensional κ (ρ.cocycles A S.set) := Selmer.finite_cocycles (E.complex.mono F.le) S.isLevel hρ
  have : FiniteDimensional κ (ρ.SelmerClasses A S.set Z) := Module.Finite.map _ _
  obtain ⟨c₀, z, H⟩ : ∃ c₀ : F.G → Unit → κ, (Q → c₀ = 0) ∧ ∀ y ∈ ρ.SelmerClasses A S.set Z, ∃ a : κ, y = Submodule.Quotient.mk (a • c₀) := by
    by_cases q : Q
    · exact ⟨0, fun _ => rfl, fun y hy => ⟨0, by rw [Submodule.finrank_eq_zero.1 (h0 q)] at hy; simpa using hy⟩⟩
    · obtain ⟨⟨⟨v⟩, _⟩, hv⟩ := finrank_le_one_iff.1 h
      exact ⟨v, q.elim, fun y hy => (hv ⟨y, hy⟩).imp fun a ha => (congrArg Subtype.val ha).symm⟩
  refine ⟨fun g => c₀ g (), fun q => by rw [z q]; rfl, fun c hc => ?_⟩
  obtain ⟨a, ha⟩ := H _ ⟨_, ⟨hc.cocycle e, hc.triv e hZ⟩, rfl⟩
  obtain ⟨x, hx⟩ := (Submodule.Quotient.eq _).1 ha
  refine ⟨a, x (), fun g => ?_⟩
  have : ρ.lin g x () - x () = c g - a * c₀ g () := congrFun₂ hx g ()
  rw [lin_unit e] at this
  linear_combination -this

variable (S s) in
def uc (g : F.G) : S.Λ := of ℤ_[p] (S.toCl (bif s then g⁻¹ else g))

local instance cnlZp : CA.IsCNL ℤ_[p] := {}
local instance isCompleteNoetherianLocal_lambda : CA.IsCNL S.Λ := {}
variable {𝔭 : Ideal S.Λ} [𝔭.IsPrime]

theorem line_residue (hp : (p : S.Λ) ∈ 𝔭) (free : ∀ w ∈ S, ¬ S.Collides 𝔭 w) (link : S.zeta ∈ 𝔭 → S.IsLink 𝔭)
    {ψ : F.G → 𝔭.ResidueField} (hψ : ∀ g, ψ g = algebraMap _ _ (uc S s g)) : ∃ c₀ : F.G → 𝔭.ResidueField,
    (S.zeta ∉ 𝔭 → c₀ = 0) ∧ ∀ c, IsSel S S.Λ s ψ c → ∃ a x, ∀ g, c g = a * c₀ g + x * (ψ g - 1) := by
  obtain ⟨ρ, e, cr⟩ : ∃ ρ : MatRep F.G Unit 𝔭.ResidueField, (∀ g, ρ g () () = algebraMap _ _ (uc S false g)) ∧
    BaseChange₃.corank S 𝔭 = finrank 𝔭.ResidueField (ρ.SelmerClasses S.Λ S.set (S.set \ E.P)) := ⟨_, fun g => by simp [uc], rfl⟩
  obtain ⟨hρ, si⟩ := C.selIdeal_eq (W := ℤ_[p]) (A := S.Λ) F.le S.isLevel (RingHom.id _) inferInstance e
  have e' : ∀ g, ρ.tate S.Λ g () () = algebraMap _ _ (uc S true g) := fun g => by
    rw [MatRep.tate_eq_dual (by simpa only [map_natCast] using Ideal.algebraMap_residueField_eq_zero.2 hp) F.mu]; exact e g⁻¹
  have li : ∀ {s} {ρ : MatRep F.G Unit 𝔭.ResidueField}, (∀ g, ρ g () () = algebraMap _ _ (uc S s g)) → ∀ w ∈ S, localInv ρ.lin w = ⊥ := by
    intro s ρ e w hw
    refine (Submodule.eq_bot_iff _).2 fun x hx => funext fun _ => by_contra fun ne => free w hw fun g hg => ?_
    have := fun g hg => (mul_eq_right₀ ne).1 ((lin_unit e g x ()).symm.trans (congrFun (hx g hg) ()))
    rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, map_one, sub_eq_zero]
    cases s
    · exact this g hg
    · simpa [uc] using this g⁻¹ (inv_mem hg)
  have bal := IsBalanced.xi F.le S.isLevel
  have h0 : S.zeta ∉ 𝔭 → finrank 𝔭.ResidueField (ρ.SelmerClasses S.Λ S.set (S.set \ E.P)) = 0 := fun h => by
    rw [(Selmer.selDet_ne_zero_iff F.odd bal hρ fun w hw => li e w hw.1).1 fun z => h ?_, finrank_bot]
    exact Ideal.algebraMap_residueField_eq_zero.1
      (Ideal.span_singleton_eq_bot.1 (((hρ.span_selDet bal).trans si).symm.trans (Ideal.span_singleton_eq_bot.2 z)))
  have h1 : finrank 𝔭.ResidueField (ρ.SelmerClasses S.Λ S.set (S.set \ E.P)) ≤ 1 := by
    by_cases h : S.zeta ∈ 𝔭
    exacts [cr ▸ (BaseChange₃.isSimple_of_isLink (link h)).corank_le, (h0 h).trans_le zero_le_one]
  have du := Selmer.finrank_Sel_regular F.odd bal hρ (Q := ∅) (w := Empty.elim) ⟨nofun, nofun, nofun⟩ (Set.empty_subset _)
    (fun w hw => li e w hw.1) fun w hw => li e' w hw.1.1
  rw [Fintype.sum_empty, add_zero] at du
  cases s
  · exact line_of_finrank hρ (fun g => (e g).trans (hψ g).symm) (Z := S.set \ E.P) (fun w hw => ⟨hw.1, by simpa using hw.2⟩) h1 h0
  · exact line_of_finrank (hρ.tate S.isLevel.pPlaces_subset) (fun g => (e' g).trans (hψ g).symm) (Z := S.set \ (S.set \ E.P))
      (fun w hw => by simpa using hw) (du.symm.trans_le h1) fun h => du.symm.trans (h0 h)

theorem line_extend [Field κ'] [Algebra A κ'] [Algebra κ κ'] [IsScalarTower A κ κ'] {c₀ : F.G → κ}
    (H : ∀ c, IsSel S A s ψ c → ∃ a x, ∀ g, c g = a * c₀ g + x * (ψ g - 1)) {ψ' c : F.G → κ'} (e : ∀ g, ψ' g = algebraMap κ κ' (ψ g))
    (h : IsSel S A s ψ' c) : ∃ a x, ∀ g, c g = a * algebraMap κ κ' (c₀ g) + x * (ψ' g - 1) := by
  have e' : ∀ g z, ψ' g * z = ψ g • z := fun g z => by rw [e, Algebra.smul_def]
  choose a x hax using fun l : κ' →ₗ[κ] κ => H (fun g => l (c g)) ⟨fun g g' => by simp [h.mul, e'], h.cont.map (l.restrictScalars A),
    fun g hg => by simp [h.unr g hg], fun v hv u => let ⟨x, hx⟩ := h.split v hv u; ⟨l x, fun g hg => by simp [hx g hg, e']⟩⟩
  obtain ⟨_, ⟨t, rfl⟩, m, -⟩ := h.cont
  have b := Module.finBasis κ (Submodule.span κ (t : Set κ'))
  choose l hl using fun i => LinearMap.exists_extend (b.coord i)
  refine ⟨∑ i, a (l i) • (b i : κ'), ∑ i, x (l i) • (b i : κ'), fun g => ?_⟩
  let z : Submodule.span κ (t : Set κ') := ⟨c g, Submodule.span_subset_span A κ _ (m g)⟩
  refine (congrArg Subtype.val (b.sum_repr z)).symm.trans ?_
  rw [Submodule.coe_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show b.repr z i = l i (c g) from congr($(hl i) z).symm, hax, Submodule.coe_smul]
  simp [Algebra.smul_def, e]; ring

theorem line [CA.IsCNL A] (j : S.Λ →+* A) (hj : IsLocalHom j) (h𝔭 : ∀ a, algebraMap A κ (j a) = 0 ↔ a ∈ 𝔭) (hp : (p : S.Λ) ∈ 𝔭)
    (free : ∀ w ∈ S, ¬ S.Collides 𝔭 w) (link : S.zeta ∈ 𝔭 → S.IsLink 𝔭) (hψ : ∀ g, ψ g = algebraMap A κ (j (uc S s g))) :
    ∃ c₀ : F.G → κ, (S.zeta ∉ 𝔭 → c₀ = 0) ∧ ∀ c, IsSel S A s ψ c → ∃ a x, ∀ g, c g = a * c₀ g + x * (ψ g - 1) := by
  obtain ⟨c₀, z, H⟩ := line_residue (s := s) hp free link fun _ => rfl
  let _ := j.toAlgebra
  let _ := ((algebraMap A κ).comp j).toAlgebra
  have : IsScalarTower S.Λ A κ := .of_algebraMap_eq fun _ => rfl
  have : IsLocalHom (algebraMap S.Λ A) := hj
  let _ := (Ideal.ResidueField.lift 𝔭 (algebraMap S.Λ κ) (fun a => (h𝔭 a).2) fun a ha => Ne.isUnit (mt (h𝔭 a).1 ha)).toAlgebra
  have : IsScalarTower S.Λ 𝔭.ResidueField κ := .of_algebraMap_eq fun _ => (Ideal.ResidueField.lift_algebraMap ..).symm
  obtain ⟨ρ, hρ, e⟩ : ∃ ρ : MatRep F.G Unit κ, ρ.IsRep S.Λ S.set ∧ ∀ g, ρ g () () = ψ g := by
    have r := (C.isRep_universalChar ℤ_[p] (K := F.K) S.isLevel).base κ
    have hψ : ∀ g, ψ g = algebraMap S.Λ κ (uc S s g) := hψ
    cases s
    exacts [⟨_, r, fun g => by simp [hψ, uc]⟩, ⟨_, r.dual, fun g => by simp [hψ, uc, -map_inv]⟩]
  refine ⟨fun g => algebraMap _ κ (c₀ g), fun q => by ext; simp [z q], fun c hc =>
    line_extend H (fun g => (hψ g).trans (IsScalarTower.algebraMap_apply S.Λ _ κ _)) ⟨hc.mul, ?_, hc.unr, hc.split⟩⟩
  exact (mem_contCocycles.1 ((hρ.cocycles_extend A S.isLevel.toIsPrimeSet).le (hc.cocycle e))).cont.apply ()
end ArtinAllFields.EisensteinLadder.Lo
