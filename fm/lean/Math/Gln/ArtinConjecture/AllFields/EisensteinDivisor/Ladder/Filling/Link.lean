import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.LinkContinuity
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.LinkSmoothPoint
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
noncomputable section
namespace ArtinAllFields.EisensteinLadder.FlagFilling.LinkContinuity
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O A B R : Type} [CommRing O] [IsCoef p O] [CommRing A] [IsCNL A] [CommRing B] [IsCNL B]
  [CommRing R] [IsLocalRing R] [Algebra A R] [Algebra B R] {n : ℕ} {S : F.Lev}

theorem perfect (S : F.Lev) : PerfectField (ResidueField S.Λ) :=
  have : IsLocalHom (Iwasawa.aug ℤ_[p] S.LevelClassGroup).toRingHom := ⟨fun μ => (unit_iff μ).1⟩
  have : Finite (ResidueField S.Λ) :=
    .of_injective _ (PadicInt.residueField.injective.comp (ResidueField.map (Iwasawa.aug ℤ_[p] S.LevelClassGroup).toRingHom).injective)
  .ofFinite

theorem triple_eq [PComplete p B] (hF : F.F1) (hS : S.Full) (hp : (p : R) = 0) (j : Pt ℤ_[p] S.LevelClassGroup B) [hj : IsLocalHom j] {z : Pt ℤ_[p] S.LevelClassGroup R}
    (hz : z = j.map (algebraMap B R)) (li : S.IsLink z.centre) {b c s s' e}
    (hb : IsArrow B S ((MatRep.ofChar (C.universalChar ℤ_[p] F.G S.set)).map z) b s false)
    (hc : IsArrow B S ((MatRep.ofChar (C.universalChar ℤ_[p] F.G S.set)).map z).dual c s' true) (he : IsCorner B S b c e)
    (ub : ∃ g, S.toCl g = 1 ∧ IsUnit (b g ())) (uc : ∃ g, S.toCl g = 1 ∧ IsUnit (c g⁻¹ ())) :
    z S.zeta = 0 ∧ ∃ w : Rˣ, ∀ a ∈ S.U, triple S b c s s' e a = w * z (S.zetaDifferential (S.kummerClass a)) := by
  let _ := j.toAlgebra
  let _ := z.toAlgebra
  have : IsScalarTower S.Λ B R := .of_algebraMap_eq' hz
  have : IsLocalHom (algebraMap S.Λ B) := hj
  have := perfect S
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  have hρ := C.isRep_universalChar ℤ_[p] S.isLevel
  have hU := BaseChange₃.hypU_of_full hS
  have hb' : IsArrow S.Λ S ((MatRep.ofChar (C.universalChar ℤ_[p] F.G S.set)).base R) b s false :=
    ⟨((hρ.base R).cocycles_extend B S.isLevel.1).le hb.mem, hb.split⟩
  have hc' : IsArrow S.Λ S ((MatRep.ofChar (C.universalChar ℤ_[p] F.G S.set)).base R).dual c s' true :=
    ⟨((hρ.base R).dual.cocycles_extend B S.isLevel.1).le hc.mem, hc.split⟩
  obtain ⟨e', he'⟩ := hb'.exists_corner (hρ.base R) hc' hF hS.l1
  choose! d add mul dρ dζ using fun a ha => exists_der hp (BaseChange₃.isKummer_kummerClass_of_hypU (a := a) hU ha).1
  have one {g : F.G} (h : S.toCl g = 1) : MatRep.ofChar (C.universalChar ℤ_[p] F.G S.set) g = 1 := Matrix.ext fun _ _ => by
    rw [MatRep.ofChar_apply, C.coe_universalChar, h, _root_.map_one]; rfl
  obtain ⟨z0, w, k⟩ := core' hρ hF hS.l1 (ζ := S.zeta) (hρ.span_selDet (.xi F.le S.isLevel)) hb' hc' he'
    (ub.imp fun g h => ⟨(), one h.1, h.2⟩) (uc.imp fun g h => ⟨(), one h.1, h.2⟩) d (fun a ha => ⟨add a ha, mul a ha, nofun⟩)
    (fun a ha g _ _ => by rw [MatRep.ofChar_apply]; exact dρ a ha g) (by
      obtain ⟨η, hη, k⟩ : ∃ η ∈ S.homs ℤ_[p], S.zetaMul η ∉ z.centre := by
        obtain ⟨η, a, η', b, k⟩ := li.exists_minor
        contrapose! k
        exact sub_mem (Ideal.mul_mem_right _ _ (k η a)) (Ideal.mul_mem_right _ _ (k η' b))
      obtain ⟨a, ha, e⟩ := BaseChange₃.kummerClass_surjective_of_hypU (η := BaseChange₃.bar η) hU ⟨fun g h => by simp [BaseChange₃.bar, hη.1], fun g h => by simp [BaseChange₃.bar, hη.2 g h]⟩
      exact ⟨a, ha, by rw [dζ a ha, e]; exact not_not.1 (mt (BaseChange₃.dzeta_bar_mem li.p_mem hη).1 k)⟩)
  refine ⟨z0, w, fun a ha => ?_⟩
  rw [← show d a S.zeta = z _ from dζ a ha, ← k a ha]
  exact (Mx.indep ((hρ.base R).extend B) hb hc he ⟨he'.mul, he'.cont.extend (IsCont.jacobson_le _), he'.unr⟩ ha).symm

theorem link [IsArtinianRing R] {x : Pt O (S.Tor (n + 1)) R} {i l : Fin (n + 1)} (h : IsChainPt x.centre) (hA : x.ContOver A) (hp : (p : R) = 0)
    (adj : i.1 + 1 = l.1) (cχ : IsCont A (globalCharacterAt x l)) (sep : ∀ v ∈ S.primes, ∃ g ∈ Dec v, IsUnit (globalCharacterAt x i g - globalCharacterAt x l g))
    {b c e : F.G → R} (hb : IsSel A x i l b) (hc : IsSel A x l i c)
    (ub : ∃ g, S.toCl g = 1 ∧ IsUnit (b g)) (uc : ∃ g, S.toCl g = 1 ∧ IsUnit (c g))
    (mul : ∀ g h, e (g * h) = e g + e h + c g * globalCharacterAt x l g⁻¹ * (b h * globalCharacterAt x l h⁻¹)) (cont : IsCont A e)
    (unr : ∀ g ∈ inertiaOff F.G S.set, e g = 0) {θ : S.H → R} (add : ∀ a a', θ (a * a') = θ a + θ a')
    (loc : ∀ v ∈ S.primes, ∃ s, ∀ g ∈ Dec v, (bif sd v then c g else b g) = s * (globalCharacterAt x i g - globalCharacterAt x l g) ∧
      θ (S.loc v.place g) = e g - s * (bif sd v then b g else c g) * globalCharacterAt x l g⁻¹) :
    (x.pull (S.glob i / S.glob l)).zp S.zeta = 0 ∧
      ∃ w : Rˣ, ∀ a ∈ S.U, θ a = w * (x.pull (S.glob i / S.glob l)).zp (S.zetaDifferential (S.kummerClass a)) := by
  have loc' : ∀ v ∈ S.primes, ∃ s, ∀ g ∈ Dec v, (bif up v then c g else b g) = s * (globalCharacterAt x i g - globalCharacterAt x l g) ∧
      θ (S.loc v.place g) = e g - s * (bif up v then b g else c g) * globalCharacterAt x l g⁻¹ := fun v hv => by
    obtain ⟨s, k⟩ := loc v hv
    by_cases w : Wild v
    · exact ⟨s, by rwa [sd, if_pos w] at k⟩
    obtain ⟨g₀, h₀, u⟩ := sep v hv
    obtain ⟨r, hr⟩ := u.exists_right_inv
    simp only [sd, if_neg w, show up v = false from @decide_eq_false _ (_) fun k => w (E.P_subset k), cond_true, cond_false] at k ⊢
    refine ⟨r * b g₀, fun g hg => ?_⟩
    have co : b (g * g₀) = b (g₀ * g) :=
      congrArg b (Subtype.ext (((h.deep _ (S.mem_primes.1 hv)).resolve_left w).commute ⟨hg, g.2⟩ ⟨h₀, g₀.2⟩))
    rw [hb.ext, hb.ext] at co
    have eb : b g = r * b g₀ * (globalCharacterAt x i g - globalCharacterAt x l g) := by linear_combination -b g * hr - r * co
    exact ⟨eb, by rw [(k g hg).2, (k g hg).1, eb]; ring⟩
  choose! s sp th using loc'
  obtain ⟨B, _, _, _, _, y, _, ey, ext⟩ := exists_factor (hp ▸ zero_mem _) hA
  have := isLocalHom_pull_zp y (S.glob i / S.glob l)
  have inv (g : F.G) : globalCharacterAt x l g * globalCharacterAt x l g⁻¹ = 1 := by rw [← _root_.map_mul, mul_inv_cancel, _root_.map_one]
  have li : S.IsLink (x.pull (S.glob i / S.glob l)).zp.centre := by
    obtain ⟨k, -, li, u⟩ := h.seed.seed l (by omega)
    obtain rfl := u i (Fin.lt_def.2 (by omega)) (h.chain i l adj)
    exact li
  have eρ (g : F.G) (a a' : Unit) :
      (MatRep.ofChar (C.universalChar ℤ_[p] F.G S.set)).map (x.pull (S.glob i / S.glob l)).zp g a a' = globalCharacterAt x i g * globalCharacterAt x l g⁻¹ := by
    rw [MatRep.map_apply, map_apply, MatRep.ofChar_apply, C.coe_universalChar, ← Pt.coe_chr, Pt.character_padicIntPoint, Pt.chr_pull, globalCharacterAt_apply, globalCharacterAt_apply,
      ← Units.val_mul, ← _root_.map_mul, map_inv, map_inv, ← div_eq_mul_inv]; rfl
  have key := triple_eq h.f1 h.large.toFull hp (y.pull (S.glob i / S.glob l)).zp (by rw [ey]; rfl) li
    (b := fun g _ => b g * globalCharacterAt x l g⁻¹) (c := fun g _ => c g⁻¹ * globalCharacterAt x l g) (s := fun v _ => s v) (s' := fun v _ => s v) (e := e)
  generalize (MatRep.ofChar (C.universalChar ℤ_[p] F.G S.set)).map (x.pull (S.glob i / S.glob l)).zp = ρ at eρ key
  have m₁ (g : F.G) (r : R) (a : Unit) : (ρ g *ᵥ fun _ => r) a = globalCharacterAt x i g * globalCharacterAt x l g⁻¹ * r := by simp [mulVec, dotProduct, eρ]
  have m₂ (g : F.G) (r : R) (a : Unit) : (ρ.dual g *ᵥ fun _ => r) a = globalCharacterAt x i g⁻¹ * globalCharacterAt x l g * r := by simp [mulVec, dotProduct, eρ]
  refine (key ⟨⟨fun g g' => funext fun _ => ?_, .pi fun _ => ext _ _ (hb.cont.mul (cχ.comp continuous_inv)), fun g k => funext fun _ => ?_⟩,
    fun v hv u g hg => funext fun _ => ?_⟩ ⟨⟨fun g g' => funext fun _ => ?_, .pi fun _ => ext _ _ ((hc.cont.comp continuous_inv).mul cχ),
      fun g k => funext fun _ => ?_⟩, fun v hv u g hg => funext fun _ => ?_⟩ ⟨by simpa using mul, ext _ _ cont, unr⟩
    (ub.imp fun g k => ⟨k.1, k.2.mul ((Group.isUnit _).map _)⟩)
    (uc.imp fun g k => ⟨k.1, .mul (by rw [inv_inv]; exact k.2) ((Group.isUnit _).map _)⟩)).imp_right (.imp fun w k a ha => .trans ?_ (k a ha))
  · rw [Pi.add_apply, MatRep.lin_apply, m₁, hb.ext, _root_.mul_inv_rev, _root_.map_mul]
    linear_combination b g * globalCharacterAt x l g⁻¹ * inv g'
  · exact mul_eq_zero_of_left (hb.unr g k) _
  · have := sp v hv g hg
    rw [u, cond_false] at this
    rw [Pi.sub_apply, m₁, this]
    linear_combination -s v * inv g
  · rw [Pi.add_apply, MatRep.lin_apply, m₂, _root_.mul_inv_rev, hc.ext, _root_.map_mul]
    linear_combination c g⁻¹ * globalCharacterAt x l g * inv g'
  · exact mul_eq_zero_of_left (hc.unr _ (Mx.inv_off k)) _
  · have := sp v hv _ (inv_mem hg)
    rw [u, cond_true] at this
    rw [Pi.sub_apply, m₂, this]
    linear_combination -s v * inv g
  · have := congrArg Multiplicative.toAdd
      (map_prod (MonoidHom.mk' (fun a => Multiplicative.ofAdd (θ a)) add) (fun v : S.primes => S.loc v.1.place (locRep S a v)) .univ)
    rw [Mx.prod_locRep, toAdd_prod] at this
    refine this.trans (Finset.sum_congr rfl fun v _ => (th v v.2 _ (Mx.locRep_mem a v)).trans ?_)
    rw [thetaAt]
    cases up v.1 <;> simp only [cond_true, cond_false, if_true, Bool.false_eq_true, if_false, dotProduct, Fintype.sum_unique, inv_inv] <;> ring

end ArtinAllFields.EisensteinLadder.FlagFilling.LinkContinuity
