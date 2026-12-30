import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.SphericalSquare
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.FourierResidue
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.AdelicLemmas
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.JoinClass
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EquivariantOperator.KroneckerKernel
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
open PerfectRings
open scoped Classical
open ArtinSoluble.Z.K (Af Pl idem CMTypeData Witt)
variable {p n : ℕ} [Fact p.Prime] {E k J : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J]

def kronAct (P : Set (Pl E)) : GL J E →* (J → Af E) ≃ₜ (J → Af E) := mkAct (Kron.act P) (Kron.act_one P) (Kron.act_mul P) (Kron.continuous_act P)

variable (p J) in
def Ω (P : Set (Pl E)) : Set (J → Af E) := {y | idem P • y ≠ 0 ∧ idem (ArtinAllFields.Cx.wild p E)ᶜ • y ≠ 0}

theorem mapsTo_Ω {P : Set (Pl E)} (γ) : Set.MapsTo (kronAct P γ) (Ω p J P) (Ω p J P) := fun y =>
  have h (a : Af E) (e : a • Kron.act P γ y = 0) : a • y = 0 := Kron.act_injective P γ (by rwa [Kron.act_smul, Kron.act_zero])
  And.imp (mt (h _)) (mt (h _))

theorem SchwartzSubmodule₂.hom_ext {Y N : Type} [TopologicalSpace Y] [T2Space Y] [AddCommGroup N] {O : Set Y} (a b : SchwartzSubmodule₂ (ZMod p) (ZMod p) O → N)
    (ha : ∀ f g, a (f + g) = a f + a g) (hb : ∀ f g, b (f + g) = b f + b g) (h : ∀ f U, Kron.IsTest O U → Subtype.val f = U.indicator 1 → a f = b f) (f) : a f = b f :=
  SchwartzSubmodule₂.mem_of_fibres p (B := (AddMonoidHom.mk' a ha).eqLocus (.mk' b hb)) f fun v ne w e => by
    rw [show scMul _ _ O p w v = v • w from Subtype.ext (funext fun _ => mul_comm _ _)]
    exact ZMod.smul_mem (K := AddMonoidHom.eqLocus _ _)
      (h w _ ⟨OrientedSphereDiagram.isCompact_fiber f.2.1 f.2.2.1 ne, f.2.1 _, fun y m => by_contra fun n => ne (Eq.trans (.symm m) (f.2.2.2 y n))⟩ e) v

variable (J) in
def splitPlacesHomeomorph (P : Set (Pl E)) : (J → Af E) ≃ₜ (J → half P) × (J → half Pᶜ) := (Homeomorph.piCongrRight fun _ => FayIdentity.sp P).trans
  { toFun y := (fun i => (y i).1, fun i => (y i).2), invFun y i := (y.1 i, y.2 i) }

theorem splitPlacesHomeomorph_act (P : Set (Pl E)) (γ : GL J E) (y) : splitPlacesHomeomorph J P (Kron.act P γ y) = yAct _ _ ⟨0, γ⟩ (splitPlacesHomeomorph J P y) :=
  Prod.ext ((funext (FayIdentity.hl_act_eq_sum_inv P γ y)).trans (add_eq_right.2 (line_nil (E := E) 1)).symm) (funext (FayIdentity.hl_compl_act_eq_sum P γ y))

theorem idem_mul_of {S T U : Set (Pl E)} (h : S ∩ T = U) : idem S * idem T = idem U := by
  subst h; ext v : 1
  change ArtinSoluble.Z.K.Ad.ev v (idem S * idem T) = ArtinSoluble.Z.K.Ad.ev v (idem (S ∩ T))
  simp only [map_mul, ArtinSoluble.Z.K.Ad.ev_idem]
  by_cases v ∈ S <;> by_cases v ∈ T <;> simp [*]

variable [StableData p] [Stable p] [Field k] [CharP k p] [IsAlgClosed k] [Algebra (ZMod p) k] {X : CMTypeData E p} {χ : Eˣ →* Witt p} {f : Witt p →+* k}
  (q : Kron.IsQuad X χ) (κ : Kron p 1 X.conn (f.toMonoidHom.comp χ)) {L : Pic p (GL J E)} (tw : IsTwist k (half X.connᶜ) L)
include q κ tw

theorem spherical_abs (card : Fintype.card J = n + 1) {μ z} (one : Kron.HasSymbol X.conn μ fun s => κ.c Unit (s.map (·, 0)))
    (co : (Kron.lin J X.conn (f.toMonoidHom.comp χ)).IsCocycle (n + 1) z) (sy : Kron.HasSymbol X.conn μ z) (c : List (GL J E) → SchwartzSubmodule₂ (ZMod p) (ZMod p) (Ω p J X.conn) → k)
    (add : ∀ s φ ψ, c s (φ + ψ) = c s φ + c s ψ)
    (eq : ∀ s φ U, Kron.IsTest (Ω p J X.conn) U → Subtype.val φ = U.indicator 1 → c s φ = BrauerQuotient.absKer z s U) :
    (schwartzBarResolution p (kronAct X.conn) _ mapsTo_Ω).Spherical (chr p (inverseDetCharacter (f.toMonoidHom.comp χ))) L n fun _ => c := by
  let : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  have : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have := Meas.perfect (J → half X.connᶜ) k p E
  have := PseudoMeasure.perfect (J → half X.connᶜ) k p E
  obtain ⟨D, hD⟩ := exists_kernel q κ
  obtain ⟨tr, ht⟩ := exists_tr J q κ
  obtain ⟨y, sy', ma⟩ := ht.exists_fourier tw (exists_generates J _) D
  rw [card] at ht sy'
  obtain ⟨Z, hZ⟩ := exists_sq D sy'
  let e := (Fintype.equivFinOfCardEq card).symm
  obtain ⟨u, b, u0, hb, mt'⟩ := (hZ.isJoin e (isRes D e ht sy'.tot sy'.closed ma)).eq_abs hD one co sy massPs massPs_ps
  have dom : Ω p J X.conn ⊆ (absSite J X.conn (f.toMonoidHom.comp χ)).dom := fun y h => by
    refine ⟨fun e => h.1 (funext fun i => congrArg (fun x => (x i).1) e), ?_⟩
    by_contra! e
    refine h.2 (funext fun i => .trans ?_ ((forall_char_iff p k _).1 e i))
    exact (congrArg (· * y i) (idem_mul_of (Set.inter_eq_left.2 (compl_le_compl (conn_subset_wild X))))).symm.trans (mul_assoc _ _ _)
  have s := (hZ.abs sy' (kronAct X.conn) (splitPlacesHomeomorph J X.conn).symm (fun γ y => (Homeomorph.symm_apply_eq _).2 ((splitPlacesHomeomorph_act _ γ _).trans (by simp)).symm) (mapsTo_Ω (p := p))
    fun y m => by
      obtain ⟨y, rfl⟩ := (splitPlacesHomeomorph J X.conn).surjective y
      obtain ⟨a, ξ, c, ne⟩ := @dom y (by simpa using m)
      exact ⟨a, ξ, c, by simp, ne⟩).map (Y := chr p (inverseDetCharacter (f.toMonoidHom.comp χ))) (fun _ => (u⁻¹ * ·)) (fun _ => mul_add _) (fun _ _ => mul_left_comm _ _ _)
    fun _ => IsMean₂.mul.right u⁻¹
  have : ∀ l, ∃ B : SchwartzSubmodule₂ (ZMod p) (ZMod p) (Ω p J X.conn) →+ k, ∀ f U, Kron.IsTest (Ω p J X.conn) U → Subtype.val f = U.indicator 1 → B f = b l U := fun l => by
    obtain ⟨I, hI⟩ := (hb.dist l trivial).exists_linear (R := ZMod p)
    obtain ⟨I, rfl⟩ := I.exists_extend
    exact ⟨.mk' (I ·.1) fun _ _ => I.map_add _ _, fun f U t e => (congrArg I e).trans (hI U (t.mono dom))⟩
  choose B hB using this
  replace s := s.congr (c' := fun _ l φ => c l φ - ArtinSoluble.Z.K.cob (fun l => -u⁻¹ * B l φ) l) fun j l len φ m => by
    clear m; revert φ
    refine SchwartzSubmodule₂.hom_ext _ _ (fun φ ψ => s.add j l len φ trivial ψ trivial) (fun _ _ => by simp only [add, map_add, mul_add, ArtinSoluble.Z.K.cob_add]; ring) fun φ U t e => ?_
    refine (congrArg (u⁻¹ * ·) (Eq.trans (prism_congr fun r _ h => ?_) (mt' l U len (t.mono dom)))).trans ?_
    · rw [CarrierData.homog_neg, if_pos (by rw [List.length_map]; omega)]
      refine congrArg (fun φ => massPs (Z _ (toSc φ) 0)) (funext fun y => ?_)
      change _ = U.indicator 1 ((splitPlacesHomeomorph J X.conn).symm y)
      simp [e, Set.indicator_apply]
    · simp only [eq _ φ U t e, hB _ φ U t e]
      rw [show ArtinSoluble.Z.K.cob (fun l => -u⁻¹ * b l U) l = _ from (ArtinSoluble.Z.K.map_cob (AddMonoidHom.mulLeft (-u⁻¹)) _ l).symm]
      simp [mul_add, u0, BrauerQuotient.absKer]
  cases n with
  | zero =>
    refine s.congr fun _ l len φ _ => sub_eq_self.2 (ArtinSoluble.Z.K.cob_mem (S := (⊥ : AddSubgroup k)) fun r _ h => mul_eq_zero_of_right _ ?_)
    obtain rfl : r = [] := List.length_eq_zero_iff.1 (by omega)
    exact SchwartzSubmodule₂.hom_ext _ 0 (map_add _) (by simp) (fun φ U t e => (hB _ φ U t e).trans (congrFun hb.nil U)) φ
  | succ n =>
    refine s.of_cob (b := fun _ l φ => -u⁻¹ * B l φ) ⟨by simp [mul_add], fun _ _ _ φ _ (e : φ = 0) => by simp [e], fun (γ : GL J E) l _ φ _ => ?_⟩ fun _ _ _ _ _ => sub_sub_cancel _ _
    refine (congrArg (-u⁻¹ * ·) (SchwartzSubmodule₂.hom_ext (fun φ => B (l.map (γ * ·)) (scRep (kronAct X.conn) (.trivial _ _ _) _ mapsTo_Ω γ φ))
      (inverseDetCharacter (f.toMonoidHom.comp χ) γ * B l ·) (by simp) (by simp [mul_add]) (fun φ U t e => ?_) φ)).trans (mul_left_comm _ _ _)
    rw [hB l φ U t e, ← hb.sym _ ⟨γ, rfl⟩ l U trivial (t.mono dom), ← mul_assoc, inverseDetCharacter, MonoidHom.comp_apply (f.toMonoidHom.comp χ), ← map_mul, MonoidHom.inv_apply, inv_mul_cancel, map_one, one_mul]
    exact hB _ _ (kronAct X.conn γ '' U) (t.image (kronAct X.conn γ) (mapsTo_Ω γ)) (by ext; simp [e, Homeomorph.image_eq_preimage_symm, Set.indicator_apply])

theorem exists_alpha [Nonempty J] : let a := prodAct (affAct (r := dual) (half X.conn)) ((glAct (half (ArtinAllFields.Cx.wild p E \ X.conn))).comp TwistedAffineMap.lin)
    ∃ c, OnTorus a (Fintype.card J) c ∧
      (schwartzBarResolution p a .univ).Spherical (chr p ((inverseDetCharacter (f.toMonoidHom.comp χ)).comp TwistedAffineMap.lin)) (Pic.comap TwistedAffineMap.lin L) (Fintype.card J) fun _ => c := by
  let : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  have := Meas.perfect (J → half X.connᶜ) k p E
  have := PseudoMeasure.perfect (J → half X.connᶜ) k p E
  obtain ⟨D, -⟩ := exists_kernel q κ
  obtain ⟨tr, ht⟩ := exists_tr J q κ
  obtain ⟨y, sy, ma⟩ := ht.exists_fourier tw (exists_generates J _) D
  obtain ⟨Z, hZ⟩ := exists_sq D sy
  have mem (a : Af E) : a ∈ half (ArtinAllFields.Cx.wild p E \ X.conn) ↔ idem X.connᶜ * a = a ∧ idem (ArtinAllFields.Cx.wild p E)ᶜ * a = 0 := by
    change _ = _ ↔ _
    rw [← idem_mul_of (Set.diff_eq _ _).symm, eq_sub_of_add_eq' (Kron.idem_add_compl (ArtinAllFields.Cx.wild p E))]
    have h := Kron.idem_mul_self X.connᶜ
    have h' := Kron.idem_mul_self (ArtinAllFields.Cx.wild p E)
    generalize idem X.connᶜ = x, idem (ArtinAllFields.Cx.wild p E) = w at h h'
    exact ⟨fun e => ⟨by linear_combination (1 - x) * e + w * a * h, by linear_combination (w - 1) * e - x * a * h'⟩, fun e => by linear_combination w * e.1 - e.2⟩
  have le : half (ArtinAllFields.Cx.wild p E \ X.conn) ≤ half X.connᶜ := fun a h => ((mem a).1 h).1
  exact hZ.alpha sy _ (isRes D (Fintype.equivFin J).symm ht sy.tot sy.closed ma) ⟨Submodule.inclusion le, continuous_inclusion le⟩
    ⟨_, (AdelicHalfLine.continuous_halfLine _).comp continuous_subtype_val⟩ (AdelicHalfLine.hl_coe_eq_self _) fun l => (forall_char_iff p k l).trans
    ⟨fun h => ⟨fun i => ⟨l i, (mem _).2 ⟨(l i).2, h i⟩⟩, rfl⟩, fun ⟨l', e⟩ i => e ▸ ((mem _).1 (l' i).2).2⟩

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
