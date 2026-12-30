import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.Units.CharactersAndRanks
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.S1.X
open ArtinSoluble ArtinAllFields ArtinAllFields.BaseChange₃ Iwasawa Function
open scoped ArtinAllFields.BaseChange₃.UnitsAndCharacters
variable {p : ℕ} [hpr : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev}

theorem deep_smul {g : 𝔾 p} (hg : g ∈ F.G) {w : Place p} (d : w.IsDeep F.G) : (g • w).IsDeep F.G :=
  d.conj fun x => ⟨fun h => by simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hg) h) hg,
    fun h => mul_mem (mul_mem hg h) (inv_mem hg)⟩

theorem exists_lift_char {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (free : ∀ x : G, IsOfFinOrder x → x = 1)
    (χ : G →* Multiplicative (ZMod p)) : ∃ f : G →* Multiplicative ℤ_[p], ∀ x, PadicInt.toZMod (f x).toAdd = (χ x).toAdd := by
  classical
  obtain ⟨n, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) G
  let b : Fin n → G := fun i => e.symm (1, .ofAdd (Pi.single i 1))
  let c : Fin n → ℤ_[p] := fun i => (((χ (b i)).toAdd).val : ℤ_[p])
  refine ⟨.mk' (fun x => .ofAdd (∑ i, (e x).2.toAdd i * c i)) fun x y => ?_, fun x => ?_⟩
  · rw [← ofAdd_add]; simp [add_mul, Finset.sum_add_distrib]
  · obtain ⟨⟨t, y⟩, rfl⟩ := e.symm.surjective x
    have ht : t = 1 := Subtype.ext (free _ t.2)
    subst ht
    simp only [MonoidHom.mk'_apply, toAdd_ofAdd, ContinuousMulEquiv.apply_symm_apply, map_sum, map_mul, c, map_natCast,
      ZMod.natCast_zmod_val]
    let f : Multiplicative (Fin n → ℤ_[p]) →* Multiplicative (ZMod p) :=
      .mk' (fun y => .ofAdd (∑ i, PadicInt.toZMod (y.toAdd i) * (χ (b i)).toAdd)) fun u v => by
        rw [← ofAdd_add]; simp [add_mul, Finset.sum_add_distrib]
    let g : Multiplicative (Fin n → ℤ_[p]) →* Multiplicative (ZMod p) :=
      χ.comp (e.symm.toMonoidHom.comp (MonoidHom.inr _ _))
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun (IsFiniteZpModule.pi_ext (f := ⟨f, IsFiniteZpModule.continuous f⟩) (f' := ⟨g, IsFiniteZpModule.continuous g⟩)
      fun i => show Multiplicative.ofAdd _ = g _ by simp [g, b, Pi.single_apply]; rfl) y)

variable (v : S.primes)

theorem proj_incl (h : v.1.H) : S.proj v (S.incl v.1 h) = h := Pi.mulSingle_eq_same (M := fun v : F.Prime => v.H) v.1 h

theorem exists_unit (hS : S.Full) (free : ∀ x : v.1.H, IsOfFinOrder x → x = 1)
    (l1 : ∀ η ∈ S.homs (ZMod p), (∀ w ∈ S, F.prime w ≠ v → w.IsDeep F.G → ∀ g : F.G, ↑g ∈ w.D → η g = 0) → ∃ c : ZMod p, η = c • F.σ)
    (χ : v.1.H →* Multiplicative (ZMod p)) :
    ∃ a : S.U₀, ∀ h : v.1.H, ∃ g : F.G, S.art (S.incl v.1 h) = S.toCl g ∧ S.kummerClass a.1 g = (χ h).toAdd := by
  obtain ⟨f, hf⟩ := exists_lift_char free χ
  obtain ⟨η, hη, e⟩ := exists_hom (S := S) (V := {w | w ∈ S ∧ w.IsDeep F.G ∧ F.prime w ≠ v.1})
    (fun g hg w hw => ⟨S.isLevel.stable g hg w hw.1, deep_smul hg hw.2.1, fun k =>
      hw.2.2 ((F.prime_eq_iff.2 ⟨g, hg, rfl⟩ : F.prime (g • w) = F.prime w).symm.trans k)⟩)
    (fun w hw => ⟨hw.1, hw.2.1⟩) (fun η hη k => l1 η hη fun w a b c => k w ⟨a, c, b⟩) (f.comp (S.proj v).toMonoidHom)
  obtain ⟨a, ha, ea⟩ := kummerClass_surjective_of_hypU (hypU_of_full hS) (η := bar η) ⟨by simp [bar, hη.1], fun g m => by simp [bar, hη.2 g m]⟩
  have tor : ∀ g : F.G, IsOfFinOrder (S.toCl g) → η g = 0 := fun g o => by
    obtain ⟨m, hm, em⟩ := isOfFinOrder_iff_pow_eq_one.1 o
    have one : η 1 = 0 := by simpa using hη.1 1 1
    have pw : ∀ i : ℕ, η (g ^ i) = i * η g := fun i => by
      induction i with
      | zero => simp [one]
      | succ i ih => rw [pow_succ, hη.1, ih]; push_cast; ring
    have := hη.2 _ ((QuotientGroup.eq_one_iff (g ^ m)).1 ((_root_.map_pow S.toCl g m).trans em))
    rw [pw] at this
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 hm.ne')
  refine ⟨⟨a, ha, fun g o => by simp [ea, bar, tor g o]⟩, fun h => ?_⟩
  obtain ⟨g, rfl⟩ := toCl_surjective v.1.D Set.univ h
  have hl : S.loc v.1.place g = S.incl v.1 (toCl v.1.D Set.univ g) := by rw [Fld.Lev.loc_place, cl_coe]
  refine ⟨⟨g, g.2.2⟩, ?_, ?_⟩
  · rw [← hl]; exact S.artin_loc (S.mem_primes.1 v.2) ⟨g, g.2.2⟩ g.2.1
  · rw [ea, bar, e v.1.place (S.mem_primes.1 v.2) (fun k => k.2.2 (F.prime_place _)) ⟨g, g.2.2⟩ g.2.1]
    change PadicInt.toZMod (f (S.proj v (S.loc v.1.place g))).toAdd = _
    rw [hl, proj_incl, hf]

end ArtinAllFields.CyclicPatchedModules.S1.X
