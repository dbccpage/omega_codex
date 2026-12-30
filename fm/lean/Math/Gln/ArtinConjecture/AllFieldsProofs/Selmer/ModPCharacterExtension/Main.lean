import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ModPCharacterExtension.WildPlaces
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.ModPCharacterExtension.ExtensionModPowers
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.WildClassExtensionModP
open ArtinAllFields ArtinAllFields.EF ArtinSoluble ArtinAllFields.Gal
open ArtinAllFields.EF.RankInduction₂ (WildPrime)

variable {p : ℕ} [Fact p.Prime]

theorem proj_incl_ne {E : ImagQuad p} {F : Fld E} (S : F.Lev) (u : S.primes) {v : F.Prime} (h : v.H) (ne : u.1 ≠ v) :
    S.proj u (S.incl v h) = 1 := by
  change (Pi.mulSingle v h : (w : F.Prime) → w.H) u.1 = 1
  exact Pi.mulSingle_eq_of_ne ne h

theorem pow_p_eq_one (x : Multiplicative (ZMod p)) : x ^ p = 1 := by
  change Multiplicative.ofAdd (p • Multiplicative.toAdd x) = 1
  simp

theorem ext_modp' {D : Setting p} {S : D.K.Lev} (hS : S.L1) (hd : S.IsDeep)
    (η : (v : WildPrime D.K) → v.1.H →* Multiplicative (ZMod p)) (ht : ∀ v h, IsOfFinOrder h → η v h = 1) :
    ∃ ξ : S.LevelClassGroup →* Multiplicative (ZMod p), ∀ (v : WildPrime D.K) (h : v.1.H), ξ (S.art (S.incl v.1 h)) = η v h := by
  classical
  have hF : S.Full := full_of D.f1 hS
  have surj := ArtinAllFields.BaseChange₃.UnitsAndCharacters.surj_of_full hF
  let χ0 : S.H →* Multiplicative (ZMod p) :=
    ∏ u : S.primes, if hw : Wild u.1 then (η ⟨u.1, hw⟩).comp (S.proj u).toMonoidHom else 1
  have χ0_apply (a : S.H) : χ0 a = ∏ u : S.primes, if hw : Wild u.1 then η ⟨u.1, hw⟩ (S.proj u a) else 1 := by
    simp only [χ0, MonoidHom.finsetProd_apply]
    refine Finset.prod_congr rfl fun u _ => ?_
    split_ifs <;> rfl
  have χ0_incl (v : WildPrime D.K) (h : v.1.H) : χ0 (S.incl v.1 h) = η v h := by
    rw [χ0_apply, Finset.prod_eq_single (⟨v.1, wild_mem S v⟩ : S.primes)]
    · rw [dif_pos v.2]; exact congrArg (η v) (S.proj_incl (⟨v.1, wild_mem S v⟩ : S.primes) h)
    · intro u _ hu
      split_ifs with hw
      · rw [proj_incl_ne S u h fun e => hu (Subtype.ext e), map_one]
      · rfl
    · intro hn; simp at hn
  have χ0_tors (t : S.H) (o : IsOfFinOrder t) : χ0 t = 1 := by
    rw [χ0_apply]
    refine Finset.prod_eq_one fun u _ => ?_
    split_ifs with hw
    · exact ht _ _ ((S.proj u).toMonoidHom.isOfFinOrder o)
    · rfl
  let Dp := {u : S.primes // u.1.place.IsDeep D.K.G}
  let rS : S.H →* ((u : Dp) → u.1.1.H) := MonoidHom.pi fun u => (S.proj u.1).toMonoidHom
  let r : S.U →* ((u : Dp) → u.1.1.H) := rS.comp S.U.subtype
  let φ : S.U →* Multiplicative (ZMod p) := (χ0.comp S.U.subtype)⁻¹
  obtain ⟨θ, hθ⟩ := ext_through (p := p) r φ fun a ⟨g, hg⟩ => by
    obtain ⟨t, htr, b, hb, e⟩ := ArtinAllFields.BaseChange₃.UnitsAndCharacters.exists_pow_deep hF 1 a.2 fun v d =>
      ⟨g ⟨v, d⟩, by rw [pow_one]; exact (congrFun hg ⟨v, d⟩).symm⟩
    have ot : IsOfFinOrder t := by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 htr
      exact (ArtinAllFields.BaseChange₃.UnitsAndCharacters.fin_root hF).zpow
    change (χ0 a.1)⁻¹ = 1
    rw [e, pow_one, map_mul, χ0_tors t ot, map_pow, pow_p_eq_one, mul_one, inv_one]
  let χ : S.H →* Multiplicative (ZMod p) := χ0 * θ.comp rS
  have hker : S.art.toMonoidHom.ker ≤ χ.ker := by
    intro a ha
    have hu : a ∈ S.U := (S.mem_U).2 ha
    have := hθ ⟨a, hu⟩
    rw [MonoidHom.mem_ker]
    change χ0 a * θ (rS a) = 1
    change θ (rS a) = (χ0 a)⁻¹ at this
    rw [this, mul_inv_cancel]
  refine ⟨S.art.toMonoidHom.liftOfRightInverse (Function.surjInv surj) (Function.rightInverse_surjInv surj) ⟨χ, hker⟩,
    fun v h => ?_⟩
  rw [show S.art (S.incl v.1 h) = S.art.toMonoidHom (S.incl v.1 h) from rfl, MonoidHom.liftOfRightInverse_comp_apply]
  change χ0 (S.incl v.1 h) * θ (rS (S.incl v.1 h)) = η v h
  have : rS (S.incl v.1 h) = 1 := funext fun u =>
    proj_incl_ne S u.1 h fun e => wild_not_deep v (e ▸ u.2)
  rw [this, map_one, mul_one, χ0_incl]

end ArtinAllFieldsProofs.WildClassExtensionModP
