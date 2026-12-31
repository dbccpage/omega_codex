import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation.WildBalancedCondition
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation.PowerSeriesValues
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation.AuxiliaryLevel
noncomputable section
namespace ArtinAllFields.EF.MC.Annihilation
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} {ι Λ R A A' k : Type} [Fintype ι] [DecidableEq ι]
  [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [CommRing R] [IsCNL R] [PComplete p R] [CommRing A] [CommRing A'] [Field k]
  {X Q S T : F.Lev} {γ δ : F.G → ℤ_[p]}

def pw (x : R) (γ : F.G → ℤ_[p]) : F.G →* Rˣ := (power x).comp (asHom fun g => .ofAdd (γ g))

theorem powerCharacter_apply (h : γ ∈ Tm X Q S) (x : R) (g) : pw x γ g = power x (.ofAdd (γ g)) := by
  have e : ∃ φ : F.G →* Multiplicative ℤ_[p], ⇑φ = fun g => .ofAdd (γ g) := ⟨h.1.hom.toMonoidHom, rfl⟩
  rw [pw, MonoidHom.comp_apply, asHom, dif_pos e, e.choose_spec]

theorem powerCharacter_add (a : γ ∈ Tm X Q S) (b : δ ∈ Tm X Q S) (x : R) : pw x (γ + δ) = pw x γ * pw x δ := MonoidHom.ext fun g => by
  rw [MonoidHom.mul_apply, powerCharacter_apply a, powerCharacter_apply b, powerCharacter_apply (add_mem a b), ← map_mul]; rfl

theorem powerCharacter_one_add_pow_sub_one (m : γ ∈ Tm X Q S) {x} (hx : x ∈ maximalIdeal R) (n : ℕ) : pw ((1 + x) ^ n - 1) γ = pw x (n • γ) := MonoidHom.ext fun g => by
  rw [powerCharacter_apply m, powerCharacter_apply (nsmul_mem m n), power_pow hx, Pi.smul_apply, ofAdd_nsmul, map_pow]

def charMap (e : Λ →+* R) : (F.G →* Λˣ) →* F.G →* Rˣ := MonoidHom.compHom (Units.map e.toMonoidHom)

theorem coe_charMap_apply (e : Λ →+* R) (χ : F.G →* Λˣ) (g) : (charMap e χ g).1 = e (χ g) := rfl

theorem cmap_pw_eq_pw_map (h : γ ∈ Tm X Q S) (e : Λ →+* R) [IsLocalHom e] {x} (hx : x ∈ maximalIdeal Λ) : charMap e (pw x γ) = pw (e x) γ := by
  ext g; rw [coe_charMap_apply, powerCharacter_apply h, powerCharacter_apply h, map_power e hx]

theorem map_twist (e : Λ →+* R) (ρ : MatRep F.G ι Λ) (χ) : (ρ.twist χ).map e = (ρ.map e).twist (charMap e χ) := by
  ext; simp [coe_charMap_apply]

theorem twist_mul (ρ : MatRep F.G ι A) (χ ψ) : ρ.twist (ψ * χ) = (ρ.twist χ).twist ψ := by ext; simp [mul_assoc]
theorem twist_one (ρ : MatRep F.G ι A) : ρ.twist 1 = ρ := by ext; simp
theorem powerCharacter_zero : pw (0 : R) γ = 1 := by rw [pw, power_zero]; rfl

variable (X Q S) in
def Gen (u : R) : Submonoid (F.G →* Rˣ) := .closure {χ | ∃ x, u ∣ x ∧ ∃ γ ∈ Tm X Q S, pw x γ = χ}

theorem power_mem_aux (h : γ ∈ Tm X Q S) {u x : R} (d : u ∣ x) : pw x γ ∈ Gen X Q S u := Submonoid.subset_closure ⟨x, d, γ, h, rfl⟩

theorem gen_map (e : Λ →+* R) [IsLocalHom e] {u u'} (hu : u ∈ maximalIdeal Λ) (d : u' ∣ e u) :
    Gen X Q S u ≤ (Gen X Q S u').comap (charMap e) := Submonoid.closure_le.2 <| by
  rintro _ ⟨x, hx, γ, h, rfl⟩
  exact Submonoid.mem_comap.2 (cmap_pw_eq_pw_map h e (Ideal.mem_of_dvd _ hx hu) ▸ power_mem_aux h (d.trans (map_dvd e hx)))

theorem gen_zero : Gen X Q S (0 : R) ≤ ⊥ := Submonoid.closure_le.2 <| by
  rintro _ ⟨x, hx, γ, -, rfl⟩; rw [zero_dvd_iff.1 hx]; exact powerCharacter_zero

theorem gen_spec {u : R} {χ} (h : χ ∈ Gen X Q S u) : (IsCont R fun g => (χ g).1) ∧ ∀ g, (∀ γ ∈ Tm X Q S, γ g = 0) → χ g = 1 := by
  induction h using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨x, -, γ, h, rfl⟩ := h
    simp only [powerCharacter_apply h]
    exact ⟨(isCont_power x).comp h.1.cont, fun g e => by rw [e γ h]; exact map_one _⟩
  | one => exact ⟨.const 1, fun _ _ => rfl⟩
  | mul _ _ _ _ a b => exact ⟨a.1.mul b.1, fun g e => by simp [a.2 g e, b.2 g e]⟩

theorem cpt_twist {u : R} {χ} (h : χ ∈ Gen X Q S u) (ρ : MatRep F.G ι R) (v : B.PrimesAboveP F.K) : cpt (ρ.twist χ) v = cpt ρ v :=
  MonoidHom.ext fun s => (congrArg (fun a : Rˣ => a.1 • cpt ρ v s)
    ((gen_spec h).2 _ fun _ m => m.2.1 _ (X.isLevel.pPlaces_subset (B.place_mem _)) _ (loc_mem_D v s))).trans (one_smul R _)

attribute [irreducible] pw
attribute [local irreducible] xi

structure Ok (f : Λ →+* A) (ρ : MatRep F.G ι Λ) (S : F.Lev) (c : Conds B F ι A) : Prop where
  rep : ρ.IsRep Λ S.set
  ne : (tames S).Nonempty
  cyc : IsCycles f ρ c

namespace Ok
section
variable {f : Λ →+* A} {ρ : MatRep F.G ι Λ} {c : Conds B F ι A} (h : Ok f ρ S c)
include h

theorem mono (l : S ≤ T) : Ok f ρ T c := ⟨h.rep.mono l, h.ne.mono (Set.diff_subset_diff_left l), h.cyc⟩
theorem map (a : A →+* A') : Ok (a.comp f) ρ S (c.map a) := ⟨h.rep, h.ne, cycles_map h.cyc a⟩

theorem twist {u χ} (m : χ ∈ Gen X Q S (u : Λ)) : Ok f (ρ.twist χ) S c :=
  ⟨h.rep.twist (gen_spec m).1 fun g ⟨w, hw, hg⟩ => (gen_spec m).2 g fun _ a => a.1.unr w hw g hg, h.ne,
    fun v => by rw [cpt_twist m]; exact h.cyc v⟩

theorem series : Ok (PowerSeries.map f) (ρ.map PowerSeries.C) S (c.map PowerSeries.C) := by
  have := cycles_map h.cyc PowerSeries.C
  rw [show PowerSeries.C.comp f = (PowerSeries.map f).comp PowerSeries.C from RingHom.ext (by simp)] at this
  exact ⟨h.rep.localHom _, h.ne, this⟩

theorem spec [B.Over F.G] [IsCNL A] {x} (hx : x ∈ maximalIdeal Λ) (hf : f x ∈ maximalIdeal A) {u : Λ⟦X⟧} {χ} (m : χ ∈ Gen X Q S u) :
    ∃ e : Λ⟦X⟧ →+* Λ, IsLocalHom e ∧ e .X = x ∧ (xi f (ρ.twist (charMap e χ)) S c = 0 ↔
      .X - PowerSeries.C (f x) ∣ xi (PowerSeries.map f) ((ρ.map PowerSeries.C).twist χ) S (c.map PowerSeries.C)) := by
  obtain ⟨e, l, eC, eX, ker⟩ := exists_eval hx
  obtain ⟨a, -, aC, -, ker'⟩ := exists_eval hf
  have sq : a.comp (PowerSeries.map f) = f.comp e := RingHom.ext fun P => by
    have := map_dvd (PowerSeries.map f) ((ker (P - .C (e P))).1 (by simp [eC]))
    simpa [← ker', aC, sub_eq_zero] using this
  have cc : (c.map PowerSeries.C).map a = c := by ext; exact aC _
  have rr : (ρ.map PowerSeries.C).map e = ρ := by ext; exact eC _
  have o := (h.series.twist m).map a
  rw [sq, cc] at o
  obtain ⟨v, hv⟩ := xi_map (B := B) o.rep o.ne e
  have := hv A f c o.cyc
  rw [map_twist, rr] at this
  exact ⟨e, l, eX, by rw [← ker', map_xi, sq, cc, this, (v.isUnit.map f).mul_right_eq_zero]⟩

end

variable [B.Over F.G] {f : Λ →+* k} {ρ : MatRep F.G ι Λ⟦X⟧} {c : Conds B F ι k⟦X⟧} (h : Ok (PowerSeries.map f) ρ S c)

theorem mem_of_dvd {A : Type} [CommRing A] [IsCNL A] {x : A⟦X⟧} (d : .X ∣ x) : x ∈ maximalIdeal _ := mem_max (PowerSeries.X_dvd_iff.1 d)

local instance : IsCNL k := {}

include h

theorem eventually {u χ} (m : χ ∈ Gen X Q S (u : Λ⟦X⟧⟦X⟧))
    (ne : xi (PowerSeries.map (PowerSeries.map f)) ((ρ.map PowerSeries.C).twist χ) S (c.map PowerSeries.C) ≠ 0) : ∀ᶠ n : ℕ in .cofinite,
      ∃ e : Λ⟦X⟧⟦X⟧ →+* Λ⟦X⟧, IsLocalHom e ∧ e .X = (1 + .X) ^ n - 1 ∧ xi (PowerSeries.map f) (ρ.twist (charMap e χ)) S c ≠ 0 := by
  have mem : ∀ n : ℕ, PowerSeries.map f ((1 + .X) ^ n - 1) ∈ maximalIdeal _ := fun n => mem_max (by simp)
  refine (finite_roots ne (fun a b e => pow_inj (k := k) (by simpa using e)) mem).eventually_cofinite_notMem.mono fun n hn => ?_
  obtain ⟨e, l, eX, k⟩ := h.spec (mem_max (by simp)) (mem n) m
  exact ⟨e, l, eX, mt k.1 hn⟩

theorem line (m : δ ∈ Tm X Q S) {x : Λ⟦X⟧} (d : .X ∣ x) (ne : xi (PowerSeries.map f) (ρ.twist (pw x δ)) S c ≠ 0) :
    ∀ᶠ n : ℕ in .cofinite, xi (PowerSeries.map f) (ρ.twist (pw .X (n • δ))) S c ≠ 0 := by
  have g := power_mem_aux (R := Λ⟦X⟧⟦X⟧) m (dvd_refl PowerSeries.X)
  have mX : (PowerSeries.X : Λ⟦X⟧⟦X⟧) ∈ maximalIdeal _ := mem_max PowerSeries.constantCoeff_X
  have d' : PowerSeries.X ∣ PowerSeries.map f x := by simpa using map_dvd (PowerSeries.map f) d
  obtain ⟨e, l, eX, key⟩ := h.spec (mem_of_dvd d) (mem_of_dvd d') g
  rw [cmap_pw_eq_pw_map m e mX, eX] at key
  have ev := h.eventually g fun z => ne (key.2 ((dvd_zero _).trans (zero_dvd_iff.2 z)))
  refine ev.mono ?_
  rintro n ⟨e, l, eX, ne⟩
  rw [cmap_pw_eq_pw_map m e mX, eX, powerCharacter_one_add_pow_sub_one m (mem_max (R := Λ) PowerSeries.constantCoeff_X)] at ne
  exact ne

theorem exists_line {χ} (m : χ ∈ Gen X Q S (.X : Λ⟦X⟧)) (ne : xi (PowerSeries.map f) (ρ.twist χ) S c ≠ 0) :
    ∃ γ ∈ Tm X Q S, xi (PowerSeries.map f) (ρ.twist (pw .X γ)) S c ≠ 0 := by
  induction m using Submonoid.closure_induction generalizing ρ with
  | mem _ m =>
    obtain ⟨x, d, δ, m, rfl⟩ := m
    obtain ⟨n, hn⟩ := (h.line m d ne).exists
    exact ⟨_, nsmul_mem m n, hn⟩
  | one =>
    refine ⟨0, zero_mem _, ?_⟩
    rwa [show pw (.X : Λ⟦X⟧) (0 : F.G → ℤ_[p]) = 1 from MonoidHom.ext fun g => (powerCharacter_apply (Tm X Q S).zero_mem _ g).trans (map_one _)]
  | mul χ ψ _ mψ a b =>
    rw [twist_mul] at ne
    obtain ⟨γ, m, ne⟩ := a (h.twist mψ) ne
    rw [← twist_mul, mul_comm _ ψ, twist_mul] at ne
    obtain ⟨δ, m', ne⟩ := b (h.twist (power_mem_aux m dvd_rfl)) ne
    exact ⟨_, add_mem m' m, by rwa [powerCharacter_add m' m, twist_mul]⟩

end Ok
end ArtinAllFields.EF.MC.Annihilation
