import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Units
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassFunctionLimit
open ArtinAllFields CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

open Classical in
def unitCast (K L : IntermediateField ℚ ArtinSoluble.Qb) [NumberField K] [NumberField L] : (FieldType₂ K)ˣ → (FieldType₂ L)ˣ :=
  if h : L = K then by subst h; exact id else fun _ => 1

@[simp] theorem unitCast_self (K : IntermediateField ℚ ArtinSoluble.Qb) [NumberField K] : unitCast K K = id := by simp [unitCast]

theorem isBasis_tr {p q r : ℕ} [Fact p.Prime] (K L : IntermediateField ℚ ArtinSoluble.Qb) [NumberField K] [NumberField L] (e : L = K)
    {S : Set (Pl (FieldType₂ K))} {S' : Set (Pl (FieldType₂ L))} (hS : FieldType₂.placeTransport₂ K L '' S = S') {u : Fin (r + 1) → (FieldType₂ L)ˣ} {σ : Fin (r + 1)}
    {τ : Fin (r + 1) → ArtinAllFields.Zeta.Chr q (FieldType₂ L)} {ψ : Fin (r + 1) → ArtinAllFields.Zeta.Chr p (FieldType₂ L)}
    (h : ArtinAllFields.Zeta.IsBasis (p := p) S' u σ τ ψ) :
    ArtinAllFields.Zeta.IsBasis (p := p) S (fun a => unitCast L K (u a)) σ (fun a => (τ a).comp (FieldType₂.ideleTransport K L)) (fun a => (ψ a).comp (FieldType₂.ideleTransport K L)) := by
  subst e
  simp only [FieldType₂.plc_self_eq_id, Set.image_id] at hS
  subst hS
  simpa only [unitCast_self, id, FieldType₂.idl_self_eq_id, MonoidHom.comp_id] using h

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E}

theorem neZero_q : NeZero F.q := ⟨by obtain ⟨n, -, h⟩ := F.q_spec; rw [h]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem comb_of_basis {T : F.Lev} (full : T.Full) (B : Pat.UBasis T) (η : T.LevelClassGroup →* Multiplicative (ZMod p)) :
    ∃ c : Fin (B.r + 1) → ZMod p, ∀ y : T.LevelClassGroup, (η y).toAdd = ∑ a, c a * (B.ψ a y).toAdd := by
  have hU := BaseChange₃.hypU_of_full full
  have := neZero_q (F := F)
  obtain ⟨e, e0, es⟩ := B.basis
  let f : (ZMod F.q × (Fin B.r → ℤ_[p])) →+ (F.G → ZMod p) :=
    AddMonoidHom.mk' (fun x => T.kummerClass (e (Multiplicative.ofAdd x) : T.H)) fun x y => by
      simp only [ofAdd_add, map_mul, Subgroup.coe_mul]; exact BaseChange₃.kummerClass_mul_of_hypU hU (e _).2 (e _).2
  have mem : (fun g : F.G => (η (T.toCl g)).toAdd) ∈ T.homs (ZMod p) :=
    ⟨fun g h => by simp [map_mul], fun g hg => by
      show (η (T.toCl g)).toAdd = 0
      rw [show T.toCl g = 1 from (QuotientGroup.eq_one_iff (N := ArtinSoluble.clKer F.G T.set) g).2 hg]; simp⟩
  obtain ⟨a, ha, hk⟩ := BaseChange₃.kummerClass_surjective_of_hypU hU mem
  set x := Multiplicative.toAdd (e.symm ⟨a, ha⟩) with hx
  have ha' : T.kummerClass a = f x := by simp [f, x]
  let n : Fin B.r → ℕ := fun i => (PadicInt.toZMod (x.2 i)).val
  have hw : ∀ i, ∃ w : ℤ_[p], x.2 i = (n i : ℤ_[p]) + p * w := fun i => by
    have : x.2 i - (n i : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p])} := by
      rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 this
    exact ⟨w, by rw [mul_comm, hw]; ring⟩
  choose w hw using hw
  have dec : x = x.1.val • ((1 : ZMod F.q), (0 : Fin B.r → ℤ_[p])) + ∑ i, n i • ((0 : ZMod F.q), Pi.single i (1 : ℤ_[p])) + p • ((0 : ZMod F.q), w) := by
    refine Prod.ext ?_ (funext fun j => ?_)
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, hw j]
  have pz : ∀ h : F.G → ZMod p, p • h = 0 := fun h => funext fun g => by simp [nsmul_eq_mul]
  have k0 : f ((1 : ZMod F.q), (0 : Fin B.r → ℤ_[p])) = fun g => (B.ψ 0 (T.toCl g)).toAdd := funext fun g => by
    simp only [f, AddMonoidHom.mk'_apply]; rw [← e0]; exact B.kum 0 g
  have ks : ∀ i, f ((0 : ZMod F.q), Pi.single i (1 : ℤ_[p])) = fun g => (B.ψ i.succ (T.toCl g)).toAdd := fun i => funext fun g => by
    simp only [f, AddMonoidHom.mk'_apply]; rw [← es i]; exact B.kum i.succ g
  refine ⟨Fin.cons (x.1.val : ZMod p) fun i => (n i : ZMod p), fun y => ?_⟩
  obtain ⟨g, rfl⟩ := ArtinSoluble.toCl_surjective F.G T.set y
  have := congrFun (hk.symm.trans (ha'.trans (congrArg f dec))) g
  simp only [map_add, map_sum, map_nsmul, pz, add_zero, k0, ks] at this
  rw [this, Fin.sum_univ_succ]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul, Fin.cons_zero, Fin.cons_succ]

variable {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] (C : Ctx F W) {T : F.Lev}

theorem exists_unitBasis_transfer (m : IsDeepModulus C.S T) :
    ∃ (r q : ℕ) (_ : NeZero q) (u : ℕ → Fin (r + 1) → C.D.Kˣ) (τ : ℕ → Fin (r + 1) → ArtinAllFields.Zeta.Chr q C.D.K) (ψs : ℕ → Fin (r + 1) → ArtinAllFields.Zeta.Chr p C.D.K),
      (∀ᶠ k in (ArtinSoluble.NatHyperfilter : Filter ℕ), ArtinAllFields.Zeta.IsBasis (C.D.lev T k) (u k) 0 (τ k) (ψs k)) ∧
      ∀ η : ClassGroupModTorsion T →* Multiplicative (ZMod p), ∃ c : Fin (r + 1) → ZMod p, ∀ b : ℕ → (Af C.D.K)ˣ, ∀ᶠ k in (ArtinSoluble.NatHyperfilter : Filter ℕ),
        ∑ a, c a * (ψs k a (b k)).toAdd = (η (ClassGroupModTorsion.mk T (C.D.limCl T b))).toAdd := by
  have full : T.Full := BaseChange₃.UnitsAndCharacters.full_mono C.large.toFull m.toDeepLE
  obtain ⟨B⟩ := Pat.exists_uBasis (Fld.Lev.Full.ample full)
  refine ⟨B.r, F.q, neZero_q, fun k a => unitCast (F.field k) C.D.fld (B.u k a),
    fun k a => (T.stageCharacter (B.τ a) k).comp (FixedFieldPlaces.up F C.D.fld k),
    fun k a => (T.chrCl (B.ψ a) k).comp (FixedFieldPlaces.up F C.D.fld k), ?_, fun η => ?_⟩
  · filter_upwards [B.stage, FixedFieldPlaces.ae C.D, FixedFieldPlaces.placeToStage_lev C.D T] with k st e lev
    exact isBasis_tr C.D.fld (F.field k) e lev st
  · obtain ⟨c, hc⟩ := comb_of_basis full B (η.comp (ClassGroupModTorsion.mk T).toMonoidHom)
    refine ⟨c, fun b => ?_⟩
    filter_upwards [Filter.eventually_all.2 fun a => (T.isChrCl (B.ψ_smooth a)).lim fun k => FixedFieldPlaces.up F C.D.fld k (b k)] with k hk
    rw [C.D.limCl_eq T b]
    calc _ = ∑ a, c a * (B.ψ a (T.recCl fun k => FixedFieldPlaces.up F C.D.fld k (b k))).toAdd := by simp only [MonoidHom.comp_apply, hk]
      _ = _ := (hc _).symm

end ArtinAllFieldsProofs.ClassFunctionLimit
