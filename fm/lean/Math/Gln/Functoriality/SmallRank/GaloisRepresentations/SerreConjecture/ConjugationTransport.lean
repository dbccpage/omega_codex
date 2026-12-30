import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Finiteness
import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.BigImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.ResidualData
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
section
open scoped Matrix Pointwise Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (eta kp integralCyclotomicChar Pol)
open TotallyRealModularity.SerreNebentypus (eQ IsTeichmullerCharacter)
open Matrix.GeneralLinearGroup (map)
open TotallyRealModularity.DecompositionGroupFamilies
noncomputable section
namespace TotallyRealModularity.H.g
variable {l : ℕ} [Fact l.Prime]

lemma fw0 {w : G → ℤ_[l]ˣ} {F : Fld} (tr : TR F) (t : IsTeichmullerCharacter (Gal F) w) (ev : ∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w c = 1) :
    ∃ F₀ : Fld, SolStep F F₀ ∧ TR F₀ ∧ ∀ g, g ∈ Gal F₀ ↔ g ∈ Gal F ∧ w g = 1 := by
  obtain ⟨hw, N, fN, hN⟩ := t.fz
  have fF := tr.1
  let wK : Gal F →* ℤ_[l]ˣ := MonoidHom.mk' (fun g => w g) fun a b => hw a a.2 b b.2
  let H : Subgroup G := wK.ker.map (Gal F).subtype
  have mH : ∀ g, g ∈ H ↔ g ∈ Gal F ∧ w g = 1 := fun g => ⟨by
    rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩, fun h => ⟨⟨g, h.1⟩, h.2, rfl⟩⟩
  have fS := fd_sup fF fN
  obtain ⟨F₀, f0, e0⟩ := SLTwoPerfect.fix (L := F ⊔ N) H fun g hg => by
    have := mem_Gal_sup.1 hg
    exact (mH g).2 ⟨this.1, hN g ⟨this.1, this.2⟩⟩
  have m0 : ∀ g, g ∈ Gal F₀ ↔ g ∈ Gal F ∧ w g = 1 := fun g => by rw [e0, mH]
  have HF : Gal F₀ ≤ Gal F := fun g hg => ((m0 g).1 hg).1
  have ek : (Gal F₀).subgroupOf (Gal F) = wK.ker := by
    ext x; rw [Subgroup.mem_subgroupOf, m0]; exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  have com : ∀ x y : Gal F, ⁅x, y⁆ ∈ wK.ker := fun x y => by
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)
  have nm : ((Gal F₀).subgroupOf (Gal F)).Normal := ek ▸ wK.normal_ker
  have key : derivedSeries (Gal F) 1 ≤ (Gal F₀).subgroupOf (Gal F) := by
    rw [ek, derivedSeries_succ]
    exact Subgroup.commutator_le.2 fun a _ b _ => com a b
  exact ⟨F₀, ⟨SLTwoPerfect.gal_le HF, f0, nm, SLTwoPerfect.sol_of _ key⟩, SLTwoPerfect.tr_of f0 fun c cc => (m0 c).2
      ⟨SLTwoPerfect.cc_mem tr cc, ev c (SLTwoPerfect.cc_mem tr cc) cc⟩, m0⟩

lemma le_maximalRealSubfield_of_totallyReal₂ {A L : Fld} (t : TR A) (h : A ≤ L) : A ≤ kp L := le_inf h fun x hx => by
  rw [IntermediateField.mem_fixedField_iff]
  intro c hc
  have : Subgroup.closure {c | PolarisedDeformation.GreenbergWilesCohomology.Conj c} ≤ Gal A := (Subgroup.closure_le _).2 fun c cc => SLTwoPerfect.cc_mem t cc
  exact mem_Gal.1 (this hc) x hx

lemma sim_tr {F L : Fld} {P : Ideal Zb} {s : G} (fL : FiniteDimensional ℚ L) (hc : ∀ g ∈ loc L (s • P), s⁻¹ * g * s ∈ loc F P)
    {τ₀ x τ' x' : Rep 2 (Ol l)} {X Y : GL (Fin 2) (Ol l)} (h : simB PadicHodge.D 2 l F P τ₀ x)
    (hτ : ∀ g ∈ loc L (s • P), τ' g = X * τ₀ (s⁻¹ * g * s) * X⁻¹)
    (hx : ∀ g ∈ loc L (s • P), x' g = Y * x (s⁻¹ * g * s) * Y⁻¹) : simB PadicHodge.D 2 l L (s • P) τ' x' :=
  BreuilKisin.deformationRing_hypotheses_holds.res fL le_rfl ⟨X, hτ⟩ ⟨Y, hx⟩ (BreuilKisin.deformationRing_hypotheses_holds.connects_transport_of_structure s fL hc h)

lemma iso_tr {H : Subgroup G} {s : G} {σ τ : Rep 2 (Ol l)} {X : GL (Fin 2) (Ol l)}
    (hτ : ∀ g ∈ H, τ g = X * σ (s⁻¹ * g * s) * X⁻¹) : Iso H (gen fun g => σ (s⁻¹ * g * s)) (gen τ) :=
  ⟨map (algebraMap (Ol l) (Ql l)) X, fun h hh => by simp only [gen, hτ h hh, map_mul, map_inv]⟩

lemma Pcr_smul_of_conj {F L : Fld} {P : Ideal Zb} {s : G} (fL : FiniteDimensional ℚ L) (mP : P.IsMaximal) (lP : (l : Zb) ∈ P)
    {σ τ : Rep 2 (Ol l)} {X : GL (Fin 2) (Ol l)} (hp : PadicHodge.D.IsPotentiallyCrystalline₂ F P σ)
    (hτ : ∀ g ∈ loc L (s • P), τ g = X * σ (s⁻¹ * g * s) * X⁻¹) : PadicHodge.D.IsPotentiallyCrystalline₂ L (s • P) τ := by
  obtain ⟨k', le, fk, c⟩ := hp
  obtain ⟨N, fN, leN, nN⟩ := exists_normal k'
  have fM := fd_sup fL fN
  have t : At l (L ⊔ N) (s • P) := ⟨fM, TotallyRealModularity.SolubleFieldChebotarev.max_smul mP s, (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 lP⟩
  have hc : ∀ g ∈ loc (L ⊔ N) (s • P), s⁻¹ * g * s ∈ loc k' P := fun g hg =>
    ⟨mem_Dec_smul.1 hg.1, Gal_anti leN (by simpa using nN s⁻¹ g (Gal_anti le_sup_right hg.2))⟩
  have mv := PadicHodge.move (PadicHodge.local_admissibility_laws l) t hc σ
  exact ⟨L ⊔ N, le_sup_left, fM, PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) fM le_rfl
    (iso_tr fun g hg => hτ g (loc_mono le_sup_left hg)) (mv.1 c)⟩

lemma deRham_smul_of_conj {F L : Fld} {P : Ideal Zb} {s : G} (fL : FiniteDimensional ℚ L) (mP : P.IsMaximal) (lP : (l : Zb) ∈ P)
    (hc : ∀ g ∈ loc L (s • P), s⁻¹ * g * s ∈ loc F P) {σ τ : Rep 2 (Ol l)} {X : GL (Fin 2) (Ol l)}
    (hd : PadicHodge.D.dR 2 l F P σ (eta l 2))
    (hτ : ∀ g ∈ loc L (s • P), τ g = X * σ (s⁻¹ * g * s) * X⁻¹) : PadicHodge.D.dR 2 l L (s • P) τ (eta l 2) := by
  have t : At l L (s • P) := ⟨fL, TotallyRealModularity.SolubleFieldChebotarev.max_smul mP s, (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 lP⟩
  exact PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) fL le_rfl (iso_tr hτ) ((PadicHodge.move (PadicHodge.local_admissibility_laws l) t hc σ).2 _ hd)

lemma pol_of {E : Cf l} {k L : Fld} (A : CompleteNoetherianLocalAlgebra E) {r : Rep 2 A.R} (hr : IsHom (Gal k) r) (hL : Gal L ≤ Gal k)
    (d : ∀ g ∈ Gal k, algebraMap _ A.R (integralCyclotomicChar E g) * (r g).val.det = 1) :
    Pol k L (fun g => algebraMap _ A.R (integralCyclotomicChar E g)) r := by
  intro s hs _ g hg
  have gk := hL hg
  have h1 : r 1 = 1 := hom_one hr
  have e1 : r (s * g * s⁻¹) = r s * r g * (r s)⁻¹ := by
    rw [hr _ (mul_mem hs gk) _ (inv_mem hs), hr _ hs _ gk, AutomorphyLiftingStatement.IsHom.inv hr hs]
  have e2 : r g⁻¹ = (r g)⁻¹ := AutomorphyLiftingStatement.IsHom.inv hr gk
  have t1 : (r (s * g * s⁻¹)).val.trace = (r g).val.trace := by
    rw [e1, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel]
    simp
  have t2 : ((r g)⁻¹).val = algebraMap _ A.R (integralCyclotomicChar E g) • ((r g).val.adjugate) := by
    have := d g gk
    have i : (r g).val * (algebraMap _ A.R (integralCyclotomicChar E g) • (r g).val.adjugate) = 1 := by
      rw [mul_smul_comm, Matrix.mul_adjugate, smul_smul, this, one_smul]
    exact Units.inv_eq_of_mul_eq_one_right i
  rw [t1, e2, t2, Matrix.trace_smul, Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two]
  ring

lemma exists_map_residue_eq_of_mem_range {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) (v : GL (Fin 2) (kl l)) (h : ∀ i j, v.val i j ∈ (rs E).range) :
    ∃ X : GL (Fin 2) (OE E), map (rs E) X = v := by
  choose o ho using h
  let A := LocalLiftingRing.integersCompleteLocal E fd
  let m : Matrix (Fin 2) (Fin 2) A.R := fun a b => algebraMap (OE E) A.R (o a b)
  obtain ⟨u, hu⟩ := LocalLiftingRing.A.GL_lift A m v fun a b => by
    rw [show LocalLiftingRing.A.rr A (m a b) = rs E (o a b) from LocalLiftingRing.A.residueMap_algebraMap₃ A _, ho]
  let X : GL (Fin 2) (OE E) := u
  refine ⟨X, Units.ext ?_⟩
  ext a b
  have h2 : X.val a b = o a b := congrFun₂ hu a b
  change rs E (X.val a b) = _
  rw [h2, ho]

lemma N_ex (T : Finset (Ideal Zb)) (N : Ideal Zb → Fld) (h : ∀ P ∈ T, FiniteDimensional ℚ (N P)) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ (∀ P ∈ T, N P ≤ M) ∧ ∀ s g, g ∈ Gal M → s * g * s⁻¹ ∈ Gal M := by
  have : ∃ M₀ : Fld, FiniteDimensional ℚ M₀ ∧ ∀ P ∈ T, N P ≤ M₀ := by
    induction T using Finset.induction_on with
    | empty => exact ⟨⊥, inferInstance, by simp⟩
    | insert P T _ ih =>
      obtain ⟨M, a, b⟩ := ih fun Q hQ => h Q (Finset.mem_insert_of_mem hQ)
      refine ⟨M ⊔ N P, fd_sup a (h P (Finset.mem_insert_self _ _)), fun Q hQ => ?_⟩
      rcases Finset.mem_insert.1 hQ with rfl | c
      · exact le_sup_right
      · exact (b Q c).trans le_sup_left
  obtain ⟨M₀, f, hM⟩ := this
  obtain ⟨M, fM, le, nM⟩ := exists_normal M₀
  exact ⟨M, fM, fun P hP => (hM P hP).trans le, fun s g hg => nM s g hg⟩

lemma exists_large_coefficientField {F : Fld} (fF : FiniteDimensional ℚ F) (T : Finset (Ideal Zb)) (σ : Ideal Zb → Rep 2 (Ol l))
    (hT : ∀ P ∈ T, P.IsMaximal ∧ IsRep (loc F P) (σ P)) (E₂ : Cf l) (f₂ : FiniteDimensional ℚ_[l] E₂) {ρb : Rep 2 (kl l)}
    (hh : IsHom (Gal F) ρb) (hs : Sm (Gal F) ρb) :
    ∃ E : Cf l, E₂ ≤ E ∧ FiniteDimensional ℚ_[l] E ∧ (∀ P ∈ T, LocalLiftingRing.Large E F P) ∧
      (∀ P ∈ T, ∀ g ∈ loc F P, ∀ i j, (gen (σ P) g).val i j ∈ E) ∧ ∀ g ∈ Gal F, ∀ i j, (ρb g).val i j ∈ (rs E).range := by
  have : ∃ E₃ : Cf l, E₂ ≤ E₃ ∧ FiniteDimensional ℚ_[l] E₃ ∧ ∀ P ∈ T, ∀ g ∈ loc F P, ∀ i j, (gen (σ P) g).val i j ∈ E₃ := by
    induction T using Finset.induction_on with
    | empty => exact ⟨E₂, le_rfl, f₂, by simp⟩
    | insert P T _ ih =>
      obtain ⟨E, a, b, c⟩ := ih fun Q hQ => hT Q (Finset.mem_insert_of_mem hQ)
      have hP := hT P (Finset.mem_insert_self _ _)
      obtain ⟨E', f', c'⟩ := BreuilKisin.deformationRing_hypotheses_holds.a.defFld l 2 (loc F P) (σ P) (BreuilKisin.deformationRing_hypotheses_holds.good fF hP.1) hP.2
      refine ⟨E ⊔ E', a.trans le_sup_left, IntermediateField.finiteDimensional_sup E E', fun Q hQ g hg i j => ?_⟩
      rcases Finset.mem_insert.1 hQ with rfl | h
      · exact (le_sup_right : E' ≤ E ⊔ E') (c' g hg i j)
      · exact (le_sup_left : E ≤ E ⊔ E') (c Q h g hg i j)
  obtain ⟨E₃, l₃, f₃, h₃⟩ := this
  have fin := PolarisedDeformation.th2.fin_img fF hh hs
  let s : Set (kl l) := ⋃ M ∈ ρb '' (Gal F : Set G), Set.range fun p : Fin 2 × Fin 2 => M.val p.1 p.2
  have hfin : s.Finite := fin.biUnion fun _ _ => Set.finite_range _
  obtain ⟨E, le, fE, lar, sr⟩ := PolarisedDeformation.th2.exE E₃ f₃ (T.image fun P => (F, P)) (by
    intro p hp
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hp
    exact fF) s hfin
  refine ⟨E, l₃.trans le, fE, fun P hP => lar (F, P) (Finset.mem_image_of_mem _ hP), fun P hP g hg i j => le (h₃ P hP g hg i j),
    fun g hg i j => sr ?_⟩
  exact Set.mem_biUnion (Set.mem_image_of_mem _ hg) ⟨(i, j), rfl⟩
end TotallyRealModularity.H.g
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (eta kp integralCyclotomicChar Pol Lim Pt van V One Cls AreUniversalLocalLifts)
open PolarisedDeformation.mk1 (cs aM)
open TotallyRealModularity.SerreNebentypus (eQ IsTeichmullerCharacter)
open Matrix.GeneralLinearGroup (map)
open TotallyRealModularity.DecompositionGroupFamilies
noncomputable section
namespace TotallyRealModularity.H.g
variable {l : ℕ} [Fact l.Prime]

lemma push_one {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {u : GL (Fin 2) A}
    (h : ∀ i j, f ((u.val - 1) i j) = 0) : map f u = 1 := Units.ext (by
  ext i j
  have := h i j
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
  change f (u.val i j) = _
  rw [this]
  by_cases c : i = j <;> simp [Matrix.one_apply, c])

lemma x_all {F L : Fld} {P₀ P : Ideal Zb} {s : G} {ρb : Rep 2 (kl l)} {σ x : Rep 2 (Ol l)} {Y : GL (Fin 2) (Ol l)}
    (fL : FiniteDimensional ℚ L) (hFL : F ≤ L) (hs : s ∈ Gal F) (hb : IsHom (Gal F) ρb) (mP : P.IsMaximal) (lP : (l : Zb) ∈ P)
    (e : P₀ = s • P) (hY : map (residue (Ol l)) Y = ρb s) (h1 : σ ∈ Lifts (loc F P) ρb) (h2 : PadicHodge.D.IsPotentiallyCrystalline₂ F P σ)
    (h3 : PadicHodge.D.dR 2 l F P σ (eta l 2)) (hx : ∀ g ∈ loc L P₀, x g = Y * σ (s⁻¹ * g * s) * Y⁻¹) :
    x ∈ Lifts (loc L P₀) ρb ∧ PadicHodge.D.IsPotentiallyCrystalline₂ L P₀ x ∧ PadicHodge.D.dR 2 l L P₀ x (eta l 2) := by
  subst e
  have hc : ∀ g ∈ loc L (s • P), s⁻¹ * g * s ∈ loc F P := fun g hg => conj_mem hFL hs hg
  refine ⟨⟨TensorProductLifting.IsRep.congr (isRep_move h1.1 Y hc) hx, fun g hg => ?_⟩, Pcr_smul_of_conj fL mP lP h2 hx, deRham_smul_of_conj fL mP lP hc h3 hx⟩
  have gF : g ∈ Gal F := Gal_anti hFL hg.2
  have r1 := h1.2 _ (hc g hg)
  have r2 : ρb (s⁻¹ * g * s) = (ρb s)⁻¹ * ρb g * ρb s := by
    rw [hb _ (mul_mem (inv_mem hs) gF) _ hs, hb _ (inv_mem hs) _ gF, AutomorphyLiftingStatement.IsHom.inv hb hs]
  simp only [red] at r1 ⊢
  rw [hx g hg, map_mul, map_mul, map_inv, hY, r1, r2]
  group

theorem fin_F2 {w : G → ℤ_[l]ˣ} {E : Cf l} {F F₀ L N₁ N : Fld} {T T₀ : Finset (Ideal Zb)} {B : Finset ℕ} {ρb : Rep 2 (kl l)}
    (fd : FiniteDimensional ℚ_[l] E) (fL : FiniteDimensional ℚ L) (fN : FiniteDimensional ℚ N) (hFF : F ≤ F₀) (hL : F₀ ≤ kp L)
    (w₀ : ∀ g ∈ Gal F₀, w g = 1) (hb : IsHom (Gal F) ρb) (hX : ∀ g ∈ Gal F, ∃ X : GL (Fin 2) (OE E), map (rs E) X = ρb g)
    (covB : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → ¬ PolarisedDeformation.GreenbergWilesCohomology.Out F T P)
    (outB : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Off B P → PolarisedDeformation.GreenbergWilesCohomology.Out F T P)
    (nN : ∀ s g, g ∈ Gal N₁ → s * g * s⁻¹ ∈ Gal N₁) {σ : Ideal Zb → Rep 2 (Ol l)}
    (hN : ∀ P ∈ T, (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal N₁ → σ P g = 1) {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep 2 (Rv P).R}
    {Z : ∀ P, Set (Pt (Rv P))} (lo : AreUniversalLocalLifts F ρb Rv ρv)
    (sim : ∀ P : T, (l : Zb) ∈ P.1 → ∀ y ∈ Z P, ∀ τ, IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) τ →
      simB PadicHodge.D 2 l F P.1 τ (σ P.1))
    (un : ∀ P : T, (l : Zb) ∉ P.1 → ∀ g ∈ Ine P.1 ⊓ Gal F, σ P.1 g = 1 → ∀ i j, ((ρv P g).val - 1) i j ∈ van _ (Z P))
    {x : Ideal Zb → Rep 2 (Ol l)}
    (hx : ∀ P₀ ∈ T₀, ∃ P₁ ∈ T, (l : Zb) ∈ P₁ ∧ ∃ s ∈ Gal F, ∃ Y : GL (Fin 2) (Ol l), P₀ = s • P₁ ∧
      ∀ g ∈ loc L P₀, x P₀ g = Y * σ P₁ (s⁻¹ * g * s) * Y⁻¹)
    (fu : ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R), IsDomain A.R → (l : A.R) = 0 → IsLift E (Gal L) ρb (IsLocalRing.maximalIdeal A.R) r →
      Pol (kp L) L (fun g => algebraMap _ A.R (integralCyclotomicChar E g)) r →
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (Off B P → Unram L P r) ∧ ∀ g ∈ Ine P ⊓ Gal L ⊓ Gal N₁, ¬ Off B P → r g = 1) →
      (∀ P ∈ T₀, Lim (loc L P) ρb A r fun τ => simB PadicHodge.D 2 l L P τ (x P)) →
      ∀ g ∈ Gal L ⊓ Gal N, IsIntegral (OE E) (r g).val.trace) :
    ∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R) (γ : T → GL (Fin 2) A.R) f, IsDomain A.R → (l : A.R) = 0 → SerreNebentypus.IsNebentypusGlobalLift w F T ρb A r →
      (∀ P, One A (γ P)) → Cls F ρv r γ f → (∀ P, van _ (Z P) ≤ RingHom.ker (f P)) →
      ∀ g ∈ Gal F, IsIntegral (OE E) (r g).val.trace := by
  intro A r γ f dom l0 gl one cl kf g hg
  have hFL : F ≤ L := hFF.trans (hL.trans inf_le_left)
  have le := Gal_anti hFL
  have hom := gl.lift.hom
  have kF : Gal (kp L) ≤ Gal F₀ := Gal_anti hL
  have key := fu A r dom l0 (lift_mono gl.lift le)
    (pol_of A (hom.mono (kF.trans (Gal_anti hFF))) (Gal_anti inf_le_left) fun x hx => by
      have := gl.det x (Gal_anti hFF (kF hx))
      rwa [NebentypusFiniteness.twistedCyclotomic_of_apply_eq_one (w₀ x (kF hx))] at this)
    (fun P m nl => ⟨fun o x hx => gl.unr P m (outB P m nl o) x ⟨hx.1, le hx.2⟩, fun x hx nO => by
      have hO := covB P m nO
      simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
      obtain ⟨P₀, a, s, hs, rfl⟩ := hO
      have nl₀ : (l : Zb) ∉ P₀ := fun h => nl ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
      have x₁ := conj_mem_inertia₇ hFL hs hx.1
      have x₂ : s⁻¹ * x * s ∈ Gal N₁ := by simpa using nN s⁻¹ x hx.2
      have h1 := un ⟨P₀, a⟩ nl₀ _ x₁ (hN P₀ a nl₀ _ x₁ x₂)
      have h2 : push (f ⟨P₀, a⟩ : (Rv ⟨P₀, a⟩).R →+* A.R) (ρv ⟨P₀, a⟩) (s⁻¹ * x * s) = 1 :=
        push_one _ fun i j => kf ⟨P₀, a⟩ (h1 i j)
      rw [cl ⟨P₀, a⟩ _ (mem_local_of_mem_inertia x₁)] at h2
      have h3 : r (s⁻¹ * x * s) = 1 := by
        simpa [cj] using h2
      have xF := le hx.1.2
      rw [hom _ (mul_mem (inv_mem hs) xF) _ hs, hom _ (inv_mem hs) _ xF, AutomorphyLiftingStatement.IsHom.inv hom hs] at h3
      have : r x = r s * ((r s)⁻¹ * r x * r s) * (r s)⁻¹ := by group
      rw [this, h3]; simp⟩)
    (fun P₀ hP₀ => by
      obtain ⟨P₁, a, lP₁, s, hs, Y, e, hY⟩ := hx P₀ hP₀
      subst e
      obtain ⟨X, eX⟩ := hX s hs
      refine lim_tr hFL hs hb eX (lo ⟨P₁, a⟩).1 gl.lift (f ⟨P₁, a⟩) (γ ⟨P₁, a⟩) (one _) (cl ⟨P₁, a⟩) (kf ⟨P₁, a⟩)
        (Z := Z ⟨P₁, a⟩) fun y hy σ' hp => ?_
      have hc : ∀ z ∈ loc L (s • P₁), s⁻¹ * z * s ∈ loc F P₁ := fun z hz => conj_mem hFL hs hz
      obtain ⟨⟨σ₀, h₀⟩, -⟩ := (LocalLiftingRing.ptInt l E (Rv ⟨P₁, a⟩) y fd).2.2 2 _ ρb (ρv ⟨P₁, a⟩) (lo ⟨P₁, a⟩).1
      exact sim_tr fL hc (sim ⟨P₁, a⟩ lP₁ y hy σ₀ h₀) (pt_tr hc hp h₀) hY)
  obtain ⟨m, hm, hgm⟩ := power_mem_aux (fd_sup fL fN) g
  refine tr_int _ _ (NebentypusFiniteness.det_eq hom gl.det hg) hm ?_
  have := key _ (mem_Gal_sup.1 hgm)
  rwa [hom_pow hom (hom_one hom) hg, Units.val_pow_eq_pow_val] at this
end TotallyRealModularity.H.g
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (eta kp integralCyclotomicChar Pol Lim Pt van V One Cls AreUniversalLocalLifts IsGeometricallyIrreducibleSet quotientKrullDim)
open TotallyRealModularity.SerreNebentypus (eQ eO IsTeichmullerCharacter dI)
open TotallyRealModularity.G (IsResiduallyAutomorphicOverCM LargeResidualData HasLargeImage₂ PotCrystallineOddWeightRep ResidualPotentialAutomorphy LgK ek)
open Matrix.GeneralLinearGroup (map)
open TotallyRealModularity.DecompositionGroupFamilies
noncomputable section
namespace TotallyRealModularity.H
open g
variable {l : ℕ} [Fact l.Prime]

lemma g.cnt_T {F : Fld} (fF : FiniteDimensional ℚ F) (tF : TR F) {T : Finset (Ideal Zb)}
    (cov : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ¬ PolarisedDeformation.GreenbergWilesCohomology.Out F T P) :
    3 * T.card + Module.finrank ℚ F ≤ ∑ P : T, (if (l : Zb) ∈ P.1 then 3 + PerfectRingCohomology.deg l F P.1 else 3) := by
  have e : kp F = F := le_antisymm inf_le_left (le_maximalRealSubfield_of_totallyReal₂ tF le_rfl)
  have h := PolarisedDeformation.mk1.degGe (l := l) (T := T) fF fun P m lP => by
    have hO := cov P m lP
    simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
    obtain ⟨Q, a, s, hs, rfl⟩ := hO
    exact ⟨Q, a, s, by rwa [e], rfl⟩
  rw [e] at h
  rw [Finset.sum_coe_sort T fun P => if (l : Zb) ∈ P then 3 + PerfectRingCohomology.deg l F P else 3]
  have : ∀ P ∈ T, (if (l : Zb) ∈ P then 3 + PerfectRingCohomology.deg l F P else 3) = 3 + if (l : Zb) ∈ P then PerfectRingCohomology.deg l F P else 0 := fun P _ => by
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, smul_eq_mul]
  omega

theorem potCrystallineLiftImplicationC_holds : PotCrystallineLiftImplicationC := by
  intro kw fS fW fC lgk C Q hC rpa l _ w F ρb k₀ Y hl tF rs' tw ev hdet pts
  have lp : l.Prime := Fact.out
  have l7 : 7 ≤ l := by omega
  have l2 : l ≠ 2 := by omega
  have fF := tF.1
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  let i : ZMod l →+* kl l := ZMod.castHom (dvd_refl l) (kl l)
  obtain ⟨F₀, sF, tF₀, m0⟩ := fw0 tF tw ev
  have fF₀ := tF₀.1
  have le0 : F ≤ F₀ := sF.1
  have G0 : Gal F₀ ≤ Gal F := Gal_anti le0
  have w₀ : ∀ g ∈ Gal F₀, w g = 1 := fun g hg => ((m0 g).1 hg).2
  obtain ⟨hb, Nr, fNr, kr⟩ := id rs'.fz
  have lgF := lgk l F ρb k₀ Y l7 fF rs'.fz rs'.lg
  have fzM : ∀ H : Subgroup G, H ≤ Gal F → EllipticTateModule.IsOpenKernelHom H ρb := fun H h => ⟨hb.mono h, Nr, fNr, fun g hg => kr g ⟨h hg.1, hg.2⟩⟩
  have rs₀ : LargeResidualData Q F₀ ρb k₀ Y := ⟨fzM _ G0, lgF.2.1 F₀ sF, fun g hg => rs'.cnd g (G0 hg)⟩
  have ek₀ : ∀ g ∈ Gal F₀, ek l g * (ρb g).val.det = 1 := fun g hg => by
    have := hdet g (G0 hg)
    simpa [SerreNebentypus.eZ, w₀ g hg, ek] using this
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨K, E₀, L, nL, cL, eL, gK, tK, iE, lgL, ra, -⟩ := rpa l F₀ F₀ ι ρb k₀ Y hl tF₀ fF₀ ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ rs₀ ek₀
  have fL : FiniteDimensional ℚ L := inferInstance
  have h0L : F₀ ≤ L := gK.1.trans (eL ▸ le_sup_left)
  have hFL : F ≤ L := le0.trans h0L
  have GLF := Gal_anti hFL
  have bigL : PolarisedDeformation.Big L ρb := (lgk l L ρb k₀ Y l7 fL (fzM _ GLF) lgL).1.2 fun g hg => ek₀ g (Gal_anti h0L hg)
  obtain ⟨B, hB⟩ := AutomorphicRepresentationsGL.ae_Ine_le_gal fNr
  have unrF : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P ρb := fun P m o g hg => kr g ⟨hg.2, hB P m o hg.1⟩
  obtain ⟨T, rT, nT, mem, cov⟩ := T_ex (l := l) fF B
  have outB : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Off B P → PolarisedDeformation.GreenbergWilesCohomology.Out F T P := fun P m nl o P' a sm => by
    obtain ⟨x, -, rfl⟩ := sm
    rcases mem P' a with h | h
    · exact nl ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
    · exact h ((EllipticTateModule.TeichmullerQuadraticTwisting.off_smul x).1 o)
  have pts' : ∀ P : Ideal Zb, ∃ σ, P.IsMaximal → IsPotCrystallineLocalLift w F P ρb σ := fun P => by
    by_cases m : P.IsMaximal
    · obtain ⟨σ, h⟩ := pts P m
      exact ⟨σ, fun _ => h⟩
    · exact ⟨fun _ => 1, fun h => absurd h m⟩
  choose σ hσ using pts'
  have nv : ∀ P : Ideal Zb, ∃ N : Fld, FiniteDimensional ℚ N ∧ (P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal F ⊓ Gal N, σ P g = 1) := fun P => by
    by_cases c : P.IsMaximal ∧ (l : Zb) ∉ P
    · obtain ⟨e, he, h⟩ := (hσ P c.1).off c.2
      obtain ⟨N, fN, hN⟩ := exists_open_trivial_of_torsion (hσ P c.1).lift.1 (fun g hg => mem_local_of_mem_inertia hg) l2 he h
      exact ⟨N, fN, fun _ _ => hN⟩
    · exact ⟨⊥, inferInstance, fun a b => absurd ⟨a, b⟩ c⟩
  choose Nv fNv hNv using nv
  obtain ⟨N₁, fN₁, leN, nN⟩ := N_ex T Nv fun P _ => fNv P
  have hN : ∀ P ∈ T, (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal N₁ → σ P g = 1 := fun P a nl g hg hg' =>
    hNv P (rT.1 P a) nl g ⟨hg, Gal_anti (leN P a) hg'⟩
  obtain ⟨T₀, h1, -, h3⟩ := AutomorphyLiftingStatement.reps fL (fun P => P.IsMaximal ∧ (l : Zb) ∈ P) {l} fun P h =>
    ⟨h.1, fun o => o l (Finset.mem_singleton_self _) lp h.2⟩
  have sY : ∀ P₀ : Ideal Zb, ∃ (P₁ : Ideal Zb) (s : G) (Y : GL (Fin 2) (Ol l)), P₀ ∈ T₀ →
      P₁ ∈ T ∧ (l : Zb) ∈ P₁ ∧ s ∈ Gal F ∧ P₀ = s • P₁ ∧ map (residue (Ol l)) Y = ρb s := fun P₀ => by
    by_cases c : P₀ ∈ T₀
    · have a := h1 P₀ c
      have hO := cov P₀ a.1 (.inl a.2)
      simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
      obtain ⟨P₁, b, s, hs, e⟩ := hO
      obtain ⟨Y, hY⟩ := exists_map_residue_eq (ρb s)
      exact ⟨P₁, s, Y, fun _ => ⟨b, (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).1 (e ▸ a.2), hs, e, hY⟩⟩
    · exact ⟨⊥, 1, 1, fun h => absurd h c⟩
  choose P₁ s Y hs using sY
  let x : Ideal Zb → Rep 2 (Ol l) := fun P₀ g => Y P₀ * σ (P₁ P₀) ((s P₀)⁻¹ * g * s P₀) * (Y P₀)⁻¹
  obtain ⟨E₂, N, f₂, fN, fin⟩ := fC l L N₁ ι ρb B T₀ x l2 ra bigL fN₁
    (fun P m lP => by
      obtain ⟨P', a, t, ht, e⟩ := h3 P ⟨m, lP⟩
      exact ⟨P', a, t, ht, e⟩)
    (fun P hP => by
      obtain ⟨a, b, c, e, f⟩ := hs P hP
      have m := rT.1 _ a
      have pn := hσ _ m
      exact ⟨(h1 P hP).1, (h1 P hP).2, x_all fL hFL c hb m b e f pn.lift (pn.ell b).1 (pn.ell b).2 fun _ _ => rfl⟩)
  obtain ⟨E, le₂, fE, lar, ent, ovE⟩ := exists_large_coefficientField fF T σ (fun P a => ⟨rT.1 P a, (hσ P (rT.1 P a)).lift.1⟩) E₂ f₂ hb ⟨Nr, fNr, fun g hg hN => kr g ⟨hg, hN⟩⟩
  have hX : ∀ g ∈ Gal F, ∃ X : GL (Fin 2) (OE E), map (rs E) X = ρb g := fun g hg => exists_map_residue_eq_of_mem_range fE _ (ovE g hg)
  have ovr : ∀ H : Subgroup G, H ≤ Gal F → Over E H ρb := fun H h => ⟨hb.mono h, ⟨Nr, fNr, fun g hg hN => kr g ⟨h hg, hN⟩⟩,
    fun g hg a b => ovE g (h hg) a b⟩
  have dE : ∀ g ∈ Gal F, LocalLiftingRing.rs E (SerreNebentypus.eO w E g) * (ρb g).val.det = 1 := fun g hg => by
    rw [NebentypusFiniteness.residue_twistedCyclotomic₂ i w g]
    simpa [i] using hdet g hg
  have rd : SerreNebentypus.NebentypusResidualData w F T E ρb := ⟨l2, tw, ev, tF, fE, rT, nT, fun P m o h => cov P m (.inl h) o, ovr _ le_rfl, dE,
    fun P m o => unrF P m (by
      by_contra c
      exact cov P m (.inr c) o), Pg.irr_mono bigL.1 (inf_le_inf_right _ GLF)⟩
  choose Rv ρv hU using fun P : T => LocalLiftingRing.univEx l 2 E (loc F P.1) ρb fE (LocalLiftingRing.goodLoc l F P.1 lp fF (rT.1 _ P.2)) (ovr _ inf_le_right)
  let e : T → ℕ := fun P => if (l : Zb) ∈ P.1 then 3 + PerfectRingCohomology.deg l F P.1 else 3
  have ld : ∀ P : T, LocalLiftingProblemData w E F P.1 ρb (Rv P) (ρv P) (σ P.1) := fun P => ⟨l2, fF, rT.1 _ P.2, fE, NebentypusFiniteness.teichmuller_restrict_decomposition tw, hU P,
    fun g hg => dE g hg.2, hσ _ (rT.1 _ P.2), fun g hg a b => ent _ P.2 g hg a b⟩
  have fam : ∀ P : T, ∃ Z : Set (Pt (Rv P)), (IsGeometricallyIrreducibleSet _ Z ∧ (e P + 1 : ℕ) ≤ quotientKrullDim _ (van _ Z) ∧ dI w (loc F P.1) (Rv P) (ρv P) ≤ van _ Z) ∧
      ((l : Zb) ∈ P.1 → ∀ y ∈ V _ (van _ Z), ∀ τ, IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) τ → simB PadicHodge.D 2 l F P.1 τ (σ P.1)) ∧
      ((l : Zb) ∉ P.1 → ∀ g ∈ Ine P.1 ⊓ Gal F, σ P.1 g = 1 → ∀ a b, ((ρv P g).val - 1) a b ∈ van _ Z) := fun P => by
    by_cases lP : (l : Zb) ∈ P.1
    · obtain ⟨Z, a, b, c, d⟩ := fS l w E F P.1 ρb (Rv P) (ρv P) (σ P.1) (ld P) lP (lar _ P.2)
      have he : e P = 3 + PerfectRingCohomology.deg l F P.1 := if_pos lP
      exact ⟨Z, ⟨a, by rw [he]; exact b, c⟩, fun _ => d, fun h => absurd lP h⟩
    · obtain ⟨Z, a, b, c, d⟩ := fW l w E F P.1 ρb (Rv P) (ρv P) (σ P.1) (ld P) lP
      have he : e P = 3 := if_neg lP
      exact ⟨Z, ⟨a, by rw [he]; exact b, c⟩, fun h => absurd h lP, fun _ => d⟩
  choose Z z1 z2 z3 using fam
  obtain ⟨σ', hσ', dσ, uσ, pσ⟩ := kw l w E F T ρb rd Rv ρv Z e hU z1 (cnt_T fF tF fun P m h => cov P m (.inl h))
    (fin_F2 fE fL fN le0 (le_maximalRealSubfield_of_totallyReal₂ tF₀ h0L) w₀ hb hX (fun P m c => cov P m (.inr c)) outB nN hN hU
      (fun P lP y hy τ p => z2 P lP y (fun a ha => PolarisedDeformation.ca1.mem_van.1 ha y hy) τ p) z3 (x := x)
      (fun P hP => by
        obtain ⟨a, b, c, d, -⟩ := hs P hP
        exact ⟨_, a, b, _, c, _, d, fun _ _ => rfl⟩)
      (fin E le₂ fE))
  have hom := hσ'.1.1
  have tr : ∀ (γ : GL (Fin 2) (Ol l)) (t : G), t ∈ Gal F → ∀ g ∈ Gal F,
      σ' g = (σ' t * γ⁻¹) * cj γ σ' (t⁻¹ * g * t) * (σ' t * γ⁻¹)⁻¹ := fun γ t ht g hg => by
    simp only [cj]
    rw [hom _ (mul_mem (inv_mem ht) hg) _ ht, hom _ (inv_mem ht) _ hg, AutomorphyLiftingStatement.IsHom.inv hom ht]
    group
  refine ⟨σ', ⟨hσ'.1, ⟨insert l B, fun P m o => uσ P m (outB P m (o l (Finset.mem_insert_self _ _) lp)
      fun p hp pp => o p (Finset.mem_insert_of_mem hp) pp)⟩, fun P m nl => ?_, ⟨F₀, tF₀, sF, fun g hg => ?_⟩, fun P m lP => ?_⟩, hσ'.2⟩
  · by_cases hO : PolarisedDeformation.GreenbergWilesCohomology.Out F T P
    · exact ⟨⊥, inferInstance, fun g hg => uσ P m hO g hg.1⟩
    · simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
      obtain ⟨P₀, a, t, ht, rfl⟩ := hO
      have nl₀ : (l : Zb) ∉ P₀ := fun h => nl ((EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).2 h)
      obtain ⟨γ, y, hy, hp⟩ := pσ ⟨P₀, a⟩
      refine ⟨N₁, fN₁, fun g hg => ?_⟩
      have x₁ := conj_mem_inertia₇ le_rfl ht hg.1
      have x₂ : t⁻¹ * g * t ∈ Gal N₁ := by simpa using nN t⁻¹ g hg.2
      have h1 := z3 ⟨P₀, a⟩ nl₀ _ x₁ (hN P₀ a nl₀ _ x₁ x₂)
      have h2 : push (y : (Rv ⟨P₀, a⟩).R →+* Ql l) (ρv ⟨P₀, a⟩) (t⁻¹ * g * t) = 1 := push_one _ fun i j => hy (h1 i j)
      rw [hp _ (mem_local_of_mem_inertia x₁)] at h2
      have h3 : cj γ σ' (t⁻¹ * g * t) = 1 := gen_inj (by simpa [gen] using h2)
      rw [tr γ t ht g hg.1.2, h3]; simp
  · have := dσ g (G0 hg)
    simpa [eQ, w₀ g hg] using this
  · have hO := cov P m (.inl lP)
    simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at hO
    obtain ⟨P₀, a, t, ht, rfl⟩ := hO
    have lP₀ : (l : Zb) ∈ P₀ := (EllipticTateModule.TeichmullerQuadraticTwisting.nat_smul_mem _ _).1 lP
    obtain ⟨γ, y, hy, hp⟩ := pσ ⟨P₀, a⟩
    have m₀ := rT.1 _ a
    have S := z2 ⟨P₀, a⟩ lP₀ y hy _ hp
    obtain ⟨X, -, c1, c2, h, d1, d2, -⟩ := S.2.2.2.2.2 lP₀
    have at₀ : At l F P₀ := ⟨fF, m₀, lP₀⟩
    have pn := hσ _ m₀
    have u := (BreuilKisin.deformationRing_hypotheses_holds.L.uniq 2 l F P₀ (σ P₀) h (eta l 2) at₀ pn.lift.1 d2).1 (pn.ell lP₀).2
    have d3 : PadicHodge.D.dR 2 l F P₀ (cj γ σ') (eta l 2) := (BreuilKisin.deformationRing_hypotheses_holds.L.uniq 2 l F P₀ _ h (eta l 2) at₀ S.2.2.1 d1).2 u
    have hτ : ∀ g ∈ loc F (t • P₀), σ' g = (σ' t * γ⁻¹) * cj γ σ' (t⁻¹ * g * t) * (σ' t * γ⁻¹)⁻¹ :=
      fun g hg => tr γ t ht g hg.2
    have e : eta l 2 = fun _ => (Multiset.range 2).map fun j : ℕ => ((0 : ℤ) + ((1 : ℕ) : ℤ) * (j : ℤ)) := by
      funext _
      simp [eta]
      exact Multiset.cons_swap 0 1 0
    exact ⟨Pcr_smul_of_conj fF m₀ lP₀ c1 hτ, e ▸ deRham_smul_of_conj fF m₀ lP₀ (fun g hg => conj_mem le_rfl ht hg) d3 hτ⟩
end TotallyRealModularity.H
end
end
