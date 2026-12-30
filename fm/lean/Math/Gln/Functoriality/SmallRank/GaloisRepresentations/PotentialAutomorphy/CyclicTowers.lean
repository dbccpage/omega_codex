import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.SolubleStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CMCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.GaloisCharacters
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {n l : ℕ} [Fact l.Prime]
def IsCyclicPrimeDegreeExtension (d : ℕ) (k k' : Fld) : Prop := d.Prime ∧ k ≤ k' ∧ ∃ (ξ : G → Multiplicative (ZMod d)) (s : G),
  IsHom (Gal k) ξ ∧ (∀ g ∈ Gal k, ξ g = 1 ↔ g ∈ Gal k') ∧ s ∈ Gal k ∧ ξ s = Multiplicative.ofAdd 1
theorem ex_zmod {Γ : Type} [Group Γ] [Finite Γ] [Nontrivial Γ] [Group.IsSolvable Γ] :
    ∃ (d : ℕ) (f : Γ →* Multiplicative (ZMod d)) (s : Γ), d.Prime ∧ f s = Multiplicative.ofAdd 1 := by
  have : Nontrivial (Abelianization Γ) :=
    QuotientGroup.nontrivial_iff.2 (Group.IsSolvable.commutator_lt_top_of_nontrivial Γ).ne
  obtain ⟨I, _, m, h1, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite (Abelianization Γ)
  obtain ⟨i⟩ : Nonempty I := by
    by_contra h
    have := not_nonempty_iff.1 h
    exact not_subsingleton _ e.toEquiv.subsingleton
  obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective (e.symm fun _ => Multiplicative.ofAdd 1)
  refine ⟨(m i).minFac, (AddMonoidHom.toMultiplicative (ZMod.castHom (m i).minFac_dvd _).toAddMonoidHom).comp
    ((Pi.evalMonoidHom _ i).comp (e.toMonoidHom.comp Abelianization.of)), s, Nat.minFac_prime (h1 i).ne', ?_⟩
  have : e (Abelianization.of s) = fun _ => Multiplicative.ofAdd 1 := (congrArg e hs).trans (e.apply_symm_apply _)
  simp [this, ZMod.cast_one (m i).minFac_dvd]
theorem tower {Q : Fld → Prop} {F' : Fld} : ∀ (N : ℕ) (F : Fld), ((Gal F').subgroupOf (Gal F)).index = N →
    SolStep F F' → (∀ d F₁ F₂, F ≤ F₁ → F₂ ≤ F' → IsCyclicPrimeDegreeExtension d F₁ F₂ → (Q F₁ ↔ Q F₂)) → (Q F ↔ Q F') := fun N => by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro F hN S h
  obtain ⟨le, fd, nm, sol⟩ := S
  have := finiteIndex_gal_of_finiteDimensional F'
  by_cases c : Nontrivial (Gal F ⧸ (Gal F').subgroupOf (Gal F))
  swap
  · have : (Gal F').subgroupOf (Gal F) = ⊤ := by simpa [QuotientGroup.nontrivial_iff] using c
    rw [le_antisymm le fun a ha => mem_of_fixed fun g hg => mem_Gal.1 (Subgroup.subgroupOf_eq_top.1 this hg) a ha]
  obtain ⟨d, f, s, hd, hs⟩ := ex_zmod (Γ := Gal F ⧸ (Gal F').subgroupOf (Gal F))
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective s
  let x := f.comp (QuotientGroup.mk' _)
  let H : Subgroup G := x.ker.map (Gal F).subtype
  have l1 : Gal F' ≤ H := fun g hg => ⟨⟨g, gal_anti le hg⟩, by
    show f _ = 1
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff (N := (Gal F').subgroupOf (Gal F)) _).2 hg, map_one], rfl⟩
  have hH : IsOpen (H : Set G) := Subgroup.isOpen_mono l1 (isOpen_Gal F')
  let k : Fld := IntermediateField.fixedField H
  have e : Gal k = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩
  have l2 : Gal k ≤ Gal F := e ▸ Subgroup.map_subtype_le _
  have a1 : F ≤ k := fun a ha => mem_of_fixed fun g hg => mem_Gal.1 (l2 hg) a ha
  have a2 : k ≤ F' := fun a ha => mem_of_fixed fun g hg => mem_Gal.1 (e ▸ l1 hg) a ha
  have mk : ∀ g : Gal F, x g = 1 ↔ (g : G) ∈ Gal k := fun g => by
    rw [e]; exact ⟨fun h => ⟨g, h, rfl⟩, fun ⟨y, h, e⟩ => Subtype.ext e ▸ h⟩
  have : Fact d.Prime := ⟨hd⟩
  refine (h d F k le_rfl a2 ⟨hd, a1, R.ext1 x, s, fun a ha b hb => by
    rw [R.ext1_mem _ ha, R.ext1_mem _ hb, R.ext1_mem _ (mul_mem ha hb), ← map_mul]; rfl,
    fun g hg => by rw [R.ext1_mem _ hg, mk], s.2, (R.ext1_coe _ _).trans hs⟩).trans
    (ih _ ?_ k rfl ?_ fun d F₁ F₂ a => h d F₁ F₂ (a1.trans a))
  · rw [← hN]
    have m := Subgroup.relIndex_mul_relIndex (Gal F') (Gal k) (Gal F) (gal_anti a2) l2
    have i0 : (Gal F').relIndex (Gal F) ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have i1 : (Gal k).relIndex (Gal F) ≠ 1 := fun h => by
      have := (mk s).2 (Subgroup.relIndex_eq_one.1 h s.2)
      exact one_ne_zero (α := ZMod d) (hs.symm.trans this)
    show (Gal F').relIndex (Gal k) < (Gal F').relIndex (Gal F)
    rw [← m] at i0 ⊢
    exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero (left_ne_zero_of_mul i0))
      (Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨right_ne_zero_of_mul i0, i1⟩)
  · obtain ⟨m, hm⟩ := sol
    rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective _), Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hm
    exact WeilDeligneTheory.B.Sol.step ⟨fd, ⟨a2, fun g hg a ha => nm.conj_mem ⟨a, gal_anti le ha⟩ ha ⟨g, l2 hg⟩⟩, m,
      fun g hg => hm (map_derivedSeries_le_derivedSeries (Subgroup.inclusion l2) m ⟨g, hg, rfl⟩)⟩
theorem IsCyclicPrimeDegreeExtension.sup {d F F' E₀} (K : GaloisRepresentationFacts) (h : IsCyclicPrimeDegreeExtension d F F') (t : TR F') (hE : ImaginaryQuadratic E₀) : IsCyclicPrimeDegreeExtension d (F ⊔ E₀) (F' ⊔ E₀) := by
  obtain ⟨hd, le, ξ, s, h1, h2, h3, h4⟩ := h
  obtain ⟨-, -, -, cx, ⟨c, hc⟩, -⟩ := K.cmf F' E₀ t hE
  obtain ⟨-, -, -, -, -, tw, -⟩ := K.cmf F E₀ (t.of_le le) hE
  have c1 := gal_anti le (cx c hc).1
  obtain ⟨s', a, b⟩ : ∃ s' ∈ Gal (F ⊔ E₀), ξ s' = Multiplicative.ofAdd 1 := by
    by_cases e : s ∈ Gal E₀
    · exact ⟨s, mem_Gal_sup.2 ⟨h3, e⟩, h4⟩
    · exact ⟨s * c, mem_Gal_sup.2 ⟨mul_mem h3 c1, tw s h3 c c1 e (cx c hc).2.1⟩, by
        rw [h1 _ h3 _ c1, (h2 c c1).2 (cx c hc).1, mul_one, h4]⟩
  exact ⟨hd, sup_le_sup_right le _, ξ, s', h1.mono Gal_sup_le_left, fun g hg => by
    rw [h2 g (Gal_sup_le_left hg), mem_Gal_sup, and_iff_left (Gal_sup_le_right hg)], a, b⟩
theorem tw_of_res (hn : 0 < n) {k k' : Fld} (ι : Ql l ≃+* ℂ) (go : GalOver k k') {R r : Rep n (Ql l)}
    (hR : IsHom (Gal k) R) (hr : IsHom (Gal k) r) (i : Irr (Gal k') R) (Y : GL (Fin n) (Ql l))
    (e : ∀ g ∈ Gal k', r g = Y * R g * Y⁻¹) : ∃ χ : Gal k →* ℂˣ, (∀ g : Gal k, (g : G) ∈ Gal k' → χ g = 1) ∧
      ∀ g ∈ Gal k, r g = Y * twF ι R χ g * Y⁻¹ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have key : ∀ s : Gal k, ∃ a : Ql l, (Y⁻¹ * r s * Y * (R s)⁻¹).val = a • 1 := fun ⟨s, hs⟩ =>
    i.schur hn _ fun g hg => by
      have g' := gal_anti go.1 hg
      have h1 := e _ ((WeilDeligneTheory.GalOver.conj_iff go hs).2 hg)
      rw [hr _ (mul_mem (inv_mem hs) g') _ hs, hr _ (inv_mem hs) _ g', hr.inv hs,
        hR _ (mul_mem (inv_mem hs) g') _ hs, hR _ (inv_mem hs) _ g', hR.inv hs, e g hg] at h1
      rw [← Units.val_mul, ← Units.val_mul]; congr 1
      calc _ = Y⁻¹ * r s * (Y * ((R s)⁻¹ * R g * R s) * Y⁻¹) * Y * (R s)⁻¹ := by group
        _ = _ := by rw [← h1]; group
  choose a ha using key
  have v : ∀ s : Gal k, (Y⁻¹ * r s * Y).val = a s • (R s).val := fun s => by
    rw [← inv_mul_cancel_right (Y⁻¹ * r s * Y) (R s), Units.val_mul, ha, Matrix.smul_mul, Matrix.one_mul]
  have inj : ∀ (s : GL (Fin n) (Ql l)) (b c : Ql l), b • s.val = c • s.val → b = c := fun s b c h =>
    smul_left_injective _ s.ne_zero h
  have one : ∀ s : Gal k, (s : G) ∈ Gal k' → a s = 1 := fun s hs => inj (R s) _ _ (by
    rw [← v, e _ hs, one_smul]; congr 1; group)
  let f : Gal k →* ℂ := ι.toMonoidHom.comp ⟨⟨a, one 1 (one_mem _)⟩, fun s t => inj (R (s * t : Gal k)) _ _ (by
    show a _ • _ = (a s * a t) • _
    rw [← v, Subgroup.coe_mul, hR _ s.2 _ t.2, hr _ s.2 _ t.2, Units.val_mul (R s), ← smul_mul_smul_comm, ← v, ← v,
      ← Units.val_mul]; congr 1; group)⟩
  refine ⟨f.toHomUnits, fun g hg => Units.ext (by simp [f, one g hg]), fun g hg => ?_⟩
  rw [show twF ι R f.toHomUnits g = Y⁻¹ * r g * Y from Units.ext (by
    rw [characterTwist_val _ _ _ hg, v ⟨g, hg⟩]; simp [f])]
  group
theorem not_iso_tw (hn : 0 < n) {k k' : Fld} {ι : Ql l ≃+* ℂ} (le : k ≤ k') {R : Rep n (Ql l)} (i : Irr (Gal k') R)
    {χ : Gal k →* ℂˣ} (h : ∀ g : Gal k, (g : G) ∈ Gal k' → χ g = 1) (e : Iso (Gal k) R (twF ι R χ)) (g) : χ g = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨Y, e⟩ := e
  obtain ⟨a, ha⟩ := i.schur hn Y.val fun g hg => by
    have := e g (gal_anti le hg)
    rw [show twF ι R χ g = R g from Units.ext (by rw [characterTwist_val _ _ _ (gal_anti le hg), h _ hg]; simp),
      eq_mul_inv_iff_mul_eq] at this
    rw [← Units.val_mul, ← this, Units.val_mul]
  have := e g g.2
  rw [show Y * R g = R g * Y from Units.ext (by simp [ha]), mul_inv_cancel_right, Units.ext_iff,
    characterTwist_val _ _ _ g.2] at this
  have := smul_left_injective _ (R g).ne_zero (this.trans (one_smul _ _).symm)
  exact Units.ext (by simpa using congrArg ι this)
end AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {n l : ℕ} [Fact l.Prime]
def Gd (π : FC n) : Prop := π.Pol ∨ ∃ e, π.RegularAlgebraicEssSelfDual e
def AutW (k : Fld) (ι : Ql l ≃+* ℂ) (R : Rep n (Ql l)) : Prop :=
  ∃ π : FC n, π.k = k ∧ π.π.IsRegularAlgebraic ∧ HasFr k ι R π.sat
theorem AutW.elim {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ} {R : Rep n (Ql l)} (h : AutW k ι R) :
    ∃ π : Cusp k (Fin n), π.IsRegularAlgebraic ∧ HasFr k ι R (FC.sat ⟨k, inferInstance, π⟩) := by
  obtain ⟨⟨_, _, π⟩, rfl, h⟩ := h; exact ⟨π, h⟩
def IsConjugateDualTwist (k : Fld) (s : G) (a : ℤ) (t t' : Ideal Zb → Multiset ℂ) : Prop :=
  ForAlmostAllPrimes₂ fun Q => t' Q = (t (s • Q)).map fun α => α⁻¹ * (GaloisComparison.qq k Q : ℂ) ^ a
section
variable {F : Type} [Field F] [NumberField F]
theorem tw_tw (π : Cusp F (Fin n)) (a b : Hecke F) : (π.tw a).tw b = π.tw (a.mul b) := Subtype.ext (by
  rw [Cusp.tw_val, Cusp.tw_val, Cusp.tw_val, ← Submodule.map_comp]
  congr 1; ext f g; simp [mulFn, Hecke.mul]; ring)
theorem tw_one (π : Cusp F (Fin n)) {a : Hecke F} (h : ∀ x, a.χ x = 1) : π.tw a = π := Subtype.ext (by
  rw [Cusp.tw_val]
  exact (congrArg (fun f => Submodule.map f _) (LinearMap.ext fun f => funext fun g => by simp [mulFn, h])).trans
    (Submodule.map_id _))
theorem tw_iter (π : Cusp F (Fin n)) (η : Hecke F) (i : ℕ) : (fun π => π.tw η)^[i] π = π.tw (η.pow i) := by
  induction i with
  | zero => exact (tw_one π fun x => by simp [Hecke.pow]).symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, tw_tw]
    congr 1; exact Hecke.ext' fun x => by simp [Hecke.pow, Hecke.mul, zpow_add_one₀]
end
theorem q_ne (W : WeilDeligneTheory.T.Weil) {k : Fld} (fd : FiniteDimensional ℚ k) {P : Ideal Zb} (hP : P.IsMaximal) :
    (GaloisComparison.qq k P : ℂ) ≠ 0 := by
  have := (W.phi (ptP _ fd P hP)).2.2.1; exact Nat.cast_ne_zero.2 (by omega : (ptP _ fd P hP).q ≠ 0)
theorem isArtinCharacter_zpow {k N : Fld} [NumberField k] {χ : Gal k →* ℂˣ} {η : Hecke k} (fN : FiniteDimensional ℚ N)
    (h : ∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) (a : IsArt χ η) (i : ℤ) : IsArt (χ ^ i) (η.pow i) := fun x => by
  obtain ⟨g, e⟩ := F.toAb_surj (globalArtinMap₂ k x)
  show η.χ x ^ i = _
  rw [a, F.hecke_spec (cont_fin fN h) x g e, F.hecke_spec (cont_fin fN fun g hg => by simp [h g hg]) x g e]; simp
variable (X : SolubleAutomorphy)
include X
theorem isGal {π : FC n} (hn : 0 < n) (h : Gd π) (ι : Ql l ≃+* ℂ) : IsGal π l ι (π.r l ι) :=
  Classical.epsilon_spec (X.p n π l ι hn h)
theorem iso_r {π : FC n} (hn : 0 < n) (h : Gd π) {ι} {R : Rep n (Ql l)}
    (hR : IsRepQ (Gal π.k) R) (hs : IsSemisimpleOn₂ (Gal π.k) R) (hf : HasFr π.k ι R π.sat) :
    Iso (Gal π.k) R (gen (π.r l ι)) :=
  have g := isGal X hn h ι
  X.K.bn n l _ ι _ _ _ π.fd hR (isRep_genericFibre g.rep) hs g.ss hf (g.fr X.K)
theorem fr_of_iso {π : FC n} (hn : 0 < n) (h : Gd π) {ι} {R : Rep n (Ql l)} (e : Iso (Gal π.k) R (gen (π.r l ι))) :
    HasFr π.k ι R π.sat :=
  have g := isGal X hn h ι
  (X.K.fr n l _ ι _ _ π.fd (isRep_genericFibre g.rep) (g.fr X.K)).1 _ e.symm
theorem sat_inv (π : FC n) {g : G} (hg : g ∈ Gal π.k) : ForAlmostAllPrimes₂ fun P => π.sat (g • P) = π.sat P := by
  have := (X.K.satOps n π.k π.fd π.π).2.2.1 g (RingEquiv.refl _) fun a => (hg a).symm
  rw [((X.B.conj _ _ _ n).2 π.π).unique (isConj_cuspConj X.B _ _) (isConj_refl _)] at this
  exact this.mono fun _ _ h => h.symm
theorem conjugateDualTwist_of_polarized {k : Fld} (fd : FiniteDimensional ℚ k) {ι} {R : Rep n (Ql l)} {t} (hR : IsRepQ (Gal k) R)
    (hf : HasFr k ι R t) {c : G} (hc : IsCx c) (cc : c * c = 1) (hs : ∀ g, g ∈ Gal k ↔ c * g * c⁻¹ ∈ Gal k) {e : ℤ}
    (p : PolOddE k e R) : IsConjugateDualTwist k c (n - 1 - e) t t := by
  obtain ⟨J, -, j, hJ⟩ := p c hc
  refine (fr_pol X.K fd hR hf hs (n - 1 - e) (GeneralLinearGroup.mkOfDetNeZero J j)⁻¹ fun g hg => ?_).mono
    fun Q hQ h => ?_
  · rw [inv_eq_of_mul_eq_one_left cc, coe_units_inv]; exact GaloisRepresentationBasics.inv_pol j (hJ g hg)
  · rw [h, Multiset.map_map]
    simp [mul_comm, zpow_ne_zero _ (q_ne X.W.weil fd hQ)]
theorem unitary_of_WLift {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') {π : Cusp k (Fin n)} {π' : Cusp k' (Fin n)}
    (hn : 0 < n) (s : IsWeakLifting π ![π']) (u : π'.Unitary) : π.Unitary := by
  have K := X.K; have B := X.B; have W := X.W; have H := X.G.loc.ht
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x, u₀⟩ := π.exists_unitary
  have s' : ForAlmostAllPrimes₂ fun P => ∀ hP, resP (ptk k P hP) (ptk k' P hP) 1 (π.par (ptk k P hP)) = π'.par (ptk k' P hP) :=
    s.imp fun _ s P _ o hP => by simpa using s P hP o
  obtain ⟨P, hP, ⟨a, b⟩, s⟩ := ArthurClozelStrongLifting.ae_ex (((K.satGal.1 n ⟨k, inferInstance, π⟩).and
    (K.satGal.1 n ⟨k', inferInstance, π'⟩)).and s')
  have a1 : Unr (π.par (ptk k P hP)) := (K.parOps n (ptk k P hP) π).2.2.2.2.2.1.1 (a hP).1
  have b1 : Unr (π'.par (ptk k' P hP)) := (K.parOps n (ptk k' P hP) π').2.2.2.2.2.1.1 (b hP).1
  have e1 := ArthurClozelStrongLifting.nrm_sat B H W (ptk k' P hP) u b1
  have e0 := (K.parOps n (ptk k P hP) π).2.2.1 x
  have e2 := ArthurClozelStrongLifting.nrm_sat B H W (ptk k P hP) u₀ ((congrArg Unr e0).mpr (unr_shift.2 a1))
  have q := (W.weil.phi (ptk k P hP)).2.2.1
  have c := (a hP).2.2.1
  rw [FC.sat, dif_pos hP, twistedParam_eq_shift K, sat_shift' W.weil, Multiset.card_map] at c
  obtain ⟨-, f, f0, e3, -⟩ := W.weil.sub (ptk k P hP) (ptk k' P hP) ⟨h, rfl⟩
  have hf : 0 < relativeResidueDegree₂ k k' P := by
    rwa [relativeResidueDegree₂, show GaloisComparison.qq k' P = GaloisComparison.qq k P ^ f from e3, Nat.log_pow (show 1 < GaloisComparison.qq k P from q)]
  have e4 := (congrArg sat (s hP).symm).trans ((satRes W).1 (ptk k P hP) (ptk k' P hP) _ ⟨h, rfl⟩ a1).2
  have e5 := (congrArg sat e0).trans (sat_shift' W.weil x _)
  have := ArthurClozelStrongLifting.aux2 q (c.trans_ne hn.ne') (ArthurClozelStrongLifting.aux1 hf ((congrArg (fun T => ‖T.prod‖) e4).symm.trans e1))
    ((congrArg (fun T => ‖T.prod‖) e5).symm.trans e2)
  rwa [this, Complex.ofReal_zero, ArthurClozelStrongLifting.tw_zero] at u₀
theorem fibre {k k' : Fld} [NumberField k] [NumberField k'] {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime)
    (hn : 0 < n) {π₁ π₂ : Cusp k (Fin n)} {π' : Cusp k' (Fin n)} (e : π'.cj σ = π')
    (w1 : WBC ⟨k, inferInstance, π₁⟩ ⟨k', inferInstance, π'⟩) (w2 : WBC ⟨k, inferInstance, π₂⟩ ⟨k', inferInstance, π'⟩) :
    ∃ i : ℕ, π₂ = π₁.tw (η.pow i) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x, u⟩ := π'.exists_unitary
  have t : ∀ π : Cusp k (Fin n), WBC ⟨k, inferInstance, π⟩ ⟨k', inferInstance, π'⟩ →
      IsWeakLifting (π.twAbs x) ![π'.twAbs x] := fun π w => w.2.imp fun _ w P hP o => by
    refine (congrArg _ ((X.K.parOps n (ptk k P hP) π).2.2.1 x)).trans ((ArthurClozelStrongLifting.restrictParameter_shift _ _ _ _ _).trans ?_)
    rw [Fin.sum_univ_one]
    exact (congrArg _ (w P hP o).symm).trans ((X.K.parOps n (ptk k' P hP) π').2.2.1 x).symm
  obtain ⟨i, hi⟩ := ((X.aw k k' d s σ η C hd).2.1 n _ hn u (by rw [ArthurClozelStrongLifting.cusp_conj_twAbs, e])).2 _ _
    (unitary_of_WLift X C.le hn (t _ w1) u) (unitary_of_WLift X C.le hn (t _ w2) u) (t _ w1) (t _ w2)
  exact ⟨i, by rw [← ArthurClozelStrongLifting.tw_neg π₂ x, hi, tw_iter, ArthurClozelStrongLifting.tw_comm, ArthurClozelStrongLifting.tw_neg]⟩
theorem fr_tw {k N : Fld} [NumberField k] (fN : FiniteDimensional ℚ N) {ι : Ql l ≃+* ℂ} {R : Rep n (Ql l)}
    {χ : Gal k →* ℂˣ} {η} (h : ∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) (a : IsArt χ η) (hR : IsRepQ (Gal k) R)
    {π : Cusp k (Fin n)} (f : HasFr k ι R (FC.sat ⟨k, inferInstance, π⟩)) :
    HasFr k ι (twF ι R χ) (FC.sat ⟨k, inferInstance, π.tw η⟩) :=
  (characterTwist_spec fN ι h hR).2.2.2 _ _ f ((X.K.satOps n k inferInstance π).2.2.2.1 χ η N fN h a)
theorem up (hn : 0 < n) {d} {k k' : Fld} (fd : FiniteDimensional ℚ k) (fd' : FiniteDimensional ℚ k') (S : IsCyclicPrimeDegreeExtension d k k')
    {ι : Ql l ≃+* ℂ} {R : Rep n (Ql l)} (hR : IsRepQ (Gal k) R) (i : Irr (Gal k') R) (h : AutW k ι R) : AutW k' ι R := by
  have : NumberField k := { to_finiteDimensional := fd }
  obtain ⟨π, ra, f⟩ := h.elim
  obtain ⟨hd, le, ξ, s, h1, h2, h3, h4⟩ := S
  have : NumberField k' := { to_finiteDimensional := fd' }
  obtain ⟨σ, η, C⟩ := X.cyc _ k' d ξ s hd le h1 h2 h3 h4
  obtain ⟨χ, c, a⟩ := C.eta
  have ss := semisimple_of_irreducible₈ (i.mono (gal_anti le))
  have T := characterTwist_spec fd' ι (fun g => (c g).2) hR
  obtain ⟨π', s1, -⟩ := (X.G.ac _ _ _ _ _ _ C hd).1 n π hn fun e => by
    have := fr_tw X fd' (fun g => (c g).2) a hR f
    rw [e] at this
    have := (c _).1 (not_iso_tw hn le i (fun g => (c g).2)
      (X.K.bn n l _ ι _ _ _ fd hR T.1 ss (T.2.1 ss) f this) ⟨s, h3⟩)
    have _ : Fact d.Prime := ⟨hd⟩
    exact one_ne_zero (α := ZMod d) (h4.symm.trans ((h2 s h3).2 this))
  refine ⟨⟨_, fd', π'⟩, rfl, ra.elim fun a w => ⟨_, weight_of_embeddingParam_eq X.K _ (fun τ => congrArg pz (s1.2.1 τ)) w⟩, ?_⟩
  exact (X.K.fr n l _ ι _ _ fd' (hR.mono (gal_anti le)) ((X.K.fr n l _ ι _ _ fd hR f).2.2.2.1 _ le fd')).2.1 _
    ((((X.K.satOps n _ fd π).2.2.2.2.2 _).1 (weakBaseChange_of_strongBaseChange le s1)).2.mono fun _ _ e => e.symm)
theorem down (hn : 0 < n) {d} {k k' : Fld} [NumberField k] [NumberField k'] (S : IsCyclicPrimeDegreeExtension d k k')
    {ι : Ql l ≃+* ℂ} {R : Rep n (Ql l)} (hR : IsRepQ (Gal k) R) (i : Irr (Gal k') R)
    (H : ∀ s σ η (π : Cusp k (Fin n)) (π' : Cusp k' (Fin n)), CycExt k k' d s σ η → π.IsRegularAlgebraic → π'.cj σ = π' →
      WBC ⟨k, inferInstance, π⟩ ⟨k', inferInstance, π'⟩ → HasFr k' ι R (FC.sat ⟨k', inferInstance, π'⟩) →
      ∃ (χ : Gal k →* ℂˣ) (κ : Hecke k) (N : Fld), FiniteDimensional ℚ N ∧ (∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) ∧
        IsArt χ κ ∧ Gd ⟨k, inferInstance, π.tw κ⟩) (h : AutW k' ι R) : AutW k ι R := by
  have fd : FiniteDimensional ℚ k := inferInstance
  have fd' : FiniteDimensional ℚ k' := inferInstance
  obtain ⟨π', ra, f⟩ := h.elim
  obtain ⟨hd, le, ξ, s, h1, h2, h3, h4⟩ := S
  obtain ⟨σ, η, C⟩ := X.cyc k _ d ξ s hd le h1 h2 h3 h4
  obtain ⟨χ₀, c, -⟩ := C.eta
  have go : GalOver k k' := ⟨le, ker_norm χ₀ c (gal_anti le)⟩
  have hR' := hR.mono (gal_anti le)
  have nm : ∀ g, g ∈ Gal k' ↔ s * g * s⁻¹ ∈ Gal k' := fun g => by
    simpa using (WeilDeligneTheory.GalOver.conj_iff go (x := g) (inv_mem h3)).symm
  have F1 := X.K.fr n l _ ι _ _ fd' hR' f
  have e : π'.cj σ = π' := by
    have hc : IsRepQ (Gal k') fun g => R (s * g * s⁻¹) := ⟨fun a ha b hb => by
      rw [← hR'.1 _ ((nm a).1 ha) _ ((nm b).1 hb)]; group, hR'.2.comp (by fun_prop) fun g hg => (nm g).1 hg⟩
    refine X.K.satSMO n _ fd' _ _ ((((X.K.fr n l _ ι _ _ fd' hc (F1.2.2.2.2.2.1 s nm)).2.2.1 _
      (F1.1 _ ⟨R s, fun g hg => ?_⟩)).and ((X.K.satOps n _ fd' π').2.2.1 s σ C.res)).mono fun _ _ e => e.2.trans e.1)
    beta_reduce
    rw [hR.1 _ (mul_mem h3 (gal_anti le hg)) _ (inv_mem h3), hR.1 _ h3 _ (gal_anti le hg), hR.1.inv h3]
  obtain ⟨π, s1⟩ := ((X.G.ac _ _ _ _ _ _ C hd).2.1 n π' hn e).1
  have ra' : π.IsRegularAlgebraic := (X.K.wtOps k n π).2.2.2.1.2 fun φ => by
    obtain ⟨j, hj⟩ := exists_ext k φ
    have := (X.K.wtOps _ n π').2.2.2.1.1 ra (j.comp (algebraMap _ Qb))
    rw [((X.K.wtOps _ n π').1 _).1, s1.2.1] at this
    rw [((X.K.wtOps k n π).1 _).1, ← hj]; exact this
  have w := weakBaseChange_of_strongBaseChange (fd := fd) (fd' := fd') le s1
  obtain ⟨χ, κ, N, fN, t, a, gd⟩ := H s σ η π π' C ra' e w f
  have g := isGal X hn gd ι
  have t' : ∀ g : Gal k, (g : G) ∈ Gal N → (χ ^ (-1 : ℤ)) g = 1 := fun g hg => by simp [t g hg]
  have f1 := fr_tw X fN t' (isArtinCharacter_zpow fN t a _) (isRep_genericFibre g.rep) (g.fr X.K)
  rw [tw_tw, tw_one π (a := κ.mul (κ.pow (-1))) fun x => by
    show κ.χ x * κ.χ x ^ (-1 : ℤ) = 1; simp] at f1
  obtain ⟨r, T, f1⟩ : ∃ r : Rep n (Ql l), (IsRepQ (Gal k) r ∧ IsSemisimpleOn₂ (Gal k) r) ∧
      HasFr k ι r (FC.sat ⟨k, inferInstance, π⟩) :=
    ⟨_, ⟨(characterTwist_spec fN ι t' (isRep_genericFibre g.rep)).1, (characterTwist_spec fN ι t' (isRep_genericFibre g.rep)).2.1 g.ss⟩, f1⟩
  have r' := T.1.mono (gal_anti le)
  obtain ⟨Y, hY⟩ := X.K.bn n l _ ι R r _ fd' hR' r' (semisimple_of_irreducible₈ i) (X.K.cliff n l _ _ _ fd' le T.1.1 T.2) f
    ((X.K.fr n l _ ι _ _ fd' r' ((X.K.fr n l _ ι _ _ fd T.1 f1).2.2.2.1 _ le fd')).2.1 _
    ((((X.K.satOps n _ fd π).2.2.2.2.2 _).1 w).2.mono fun _ _ e => e.symm))
  obtain ⟨ψ, p1, p2⟩ := tw_of_res hn ι go hR.1 T.1.1 i Y hY
  have p3 : ∀ g : Gal k, (g : G) ∈ Gal k' → ψ⁻¹ g = 1 := fun g hg => by simp [p1 g hg]
  obtain ⟨μ, b, ⟨m, m0, hm⟩, -⟩ := X.art.2 k ψ⁻¹ _ fd' p3
  refine ⟨⟨k, fd, π.tw μ⟩, rfl, regularAlgebraic_twist_finite_order X.K ra' m0 hm, (X.K.fr n l _ ι _ _ fd (characterTwist_spec fd' ι p3 T.1).1
    (fr_tw X fd' p3 b T.1 f1)).1 _ (Iso.symm ⟨Y, fun g hg => Units.ext ?_⟩)⟩
  rw [characterTwist_val _ _ _ hg, p2 g hg, Units.val_mul, Units.val_mul, characterTwist_val _ _ _ hg, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, ← map_mul]
  simp
end AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {n l : ℕ} [Fact l.Prime]
section
variable {K : Type} [Field K] [NumberField K]
def hcj (κ : Hecke K) (σ : K ≃+* K) : Hecke K :=
  ⟨κ.χ.comp (ideleConjHom σ), κ.cont.comp (continuous_ideleConj σ), fun a => (congrArg κ.χ (ideleConj_principal σ a)).trans (κ.triv _)⟩
theorem heckeConj_apply (κ : Hecke K) (σ : K ≃+* K) (x) : (hcj κ σ).χ x = κ.χ (cjI σ x) := rfl
theorem cusp_conj_twist (π : Cusp K (Fin n)) (σ : K ≃+* K) (κ : Hecke K) : (π.tw κ).cj σ = (π.cj σ).tw (hcj κ σ) := Subtype.ext (by
  rw [ArthurClozelStrongLifting.cusp_conj_val, Cusp.tw_val, Cusp.tw_val, ArthurClozelStrongLifting.cusp_conj_val, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1; ext f g; simp [mulFn, LinearMap.funLeft_apply, adelicDet_adelicTransport, heckeConj_apply])
theorem isCentralCharacter_conj {π : Cusp K (Fin n)} {ω} (h : π.IsCC ω) (σ : K ≃+* K) : (π.cj σ).IsCC (hcj ω σ) := fun φ hφ z g => by
  rw [ArthurClozelStrongLifting.cusp_conj_val] at hφ
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  simp [LinearMap.funLeft_apply, adelicTransport_mul, adelicTransport_adelicScalar, h ψ hψ, heckeConj_apply]
theorem odd_pow {u : ℂˣ} (hn : Odd n) (h : u ^ 2 = 1) : u ^ (n : ℤ) = u := by
  obtain ⟨m, rfl⟩ := hn
  rw [zpow_natCast, pow_succ, pow_mul, h, one_pow, one_mul]
theorem quad_tr (hn : Odd n) {π : Cusp K (Fin n)} {μ : Hecke K} (h2 : ∀ x, μ.χ x ^ 2 = 1) {z : ℂ}
    (e : π.dual.twAbs z = π.tw μ) : ∃ κ : Hecke K, (∀ x, κ.χ x ^ 4 = 1) ∧ (π.tw κ).dual.twAbs z = π.tw κ := by
  obtain ⟨ω, c⟩ := π.exists_cc
  have c1 := cc_tw (cc_dual c) (Hecke.abs K z)
  rw [← Cusp.twAbs_eq, e] at c1
  have := (π.tw μ).cc_unique c1 (cc_tw c μ)
  obtain ⟨κ, k⟩ : ∃ κ : Hecke K, ∀ x, κ.χ x ^ 2 * μ.χ x = 1 := ⟨ω.mul (Hecke.abs K (-(n * z) / 2)), fun x => by
    have h : (ω.χ x) ^ (-1 : ℤ) * (Hecke.abs K z).χ x ^ (n : ℤ) = ω.χ x * μ.χ x ^ (n : ℤ) :=
      congrArg (fun η => η.χ x) this
    have a : (Hecke.abs K (-(n * z) / 2)).χ x ^ 2 * (Hecke.abs K z).χ x ^ (n : ℤ) = 1 := Units.ext (by
      rw [zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      show ((abI x : ℂ) ^ (-(n * z) / 2)) ^ 2 * ((abI x : ℂ) ^ z) ^ n = 1
      rw [← Complex.cpow_nat_mul, ← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ (idelicNorm_ne_zero _)]
      rw [show ((2 : ℕ) : ℂ) * (-(n * z) / 2) + n * z = 0 by push_cast; ring, Complex.cpow_zero])
    rw [odd_pow hn (h2 x), _root_.zpow_neg_one, inv_mul_eq_iff_eq_mul] at h
    show (ω.χ x * (Hecke.abs K (-(n * z) / 2)).χ x) ^ 2 * μ.χ x = 1
    rw [h] at a
    rw [mul_pow, pow_two (ω.χ x), mul_right_comm, mul_comm, mul_assoc (ω.χ x), a]⟩
  refine ⟨κ, fun x => ?_, ?_⟩
  swap
  · rw [dual_tw, ← ArthurClozelStrongLifting.tw_comm, e, tw_tw]
    refine congrArg π.tw (Hecke.ext' fun x => congrArg Units.val ?_)
    show μ.χ x * κ.χ x ^ (-1 : ℤ) = κ.χ x
    rw [_root_.zpow_neg_one, mul_inv_eq_iff_eq_mul, ← pow_two, eq_inv_of_mul_eq_one_left (k x),
      eq_inv_iff_mul_eq_one, ← pow_two, h2]
  · rw [show 4 = 2 * 2 from rfl, pow_mul, eq_inv_of_mul_eq_one_left (k x), inv_pow, h2, inv_one]
theorem quad_cm (X : SolubleAutomorphy) [IsCMField K] (hn : Odd n) {π : Cusp K (Fin n)} (ra : π.IsRegularAlgebraic) {μ : Hecke K}
    (h2 : ∀ x, μ.χ x ^ 2 = 1) (e : (π.cj (cc0 K)).dual = π.tw μ) :
    ∃ (κ : Hecke K) (r : ℕ), 0 < r ∧ (∀ x, κ.χ x ^ r = 1) ∧ (π.tw κ).cj (cc0 K) = (π.tw κ).dual := by
  obtain ⟨ω, c⟩ := π.exists_cc
  have cu := (π.tw μ).cc_unique (e ▸ cc_dual (isCentralCharacter_conj c _)) (cc_tw c μ)
  have pE : ∀ (π : Cusp K (Fin n)) (v : CP K), π.parameterAtEmbedding v.1.embedding = π.parC v := fun π v => by
    simp [Cusp.parameterAtEmbedding, InfinitePlace.not_isReal_iff_isComplex.2 v.2]
  have key : ∀ v : CP K, ∃ a : ℤ, ∀ y : ℂˣ, ω.co v y = (y / uC y) ^ a := fun v => by
    have h1 := (X.K.wtOps K n π).2.2.2.2 μ 2 two_pos h2 v.1.embedding
    rw [pE, pE, ← e, ((X.B.locInf K n _).2 v).2.1, X.B.locCj, Multiset.map_map] at h1
    have h3 := congrArg (fun M => (M.map (·.2)).sum) h1
    simp only [Multiset.map_map, Function.comp, Multiset.sum_map_neg] at h3
    have u0 : ((π.parC v).map (·.2)).sum = 0 := by linear_combination -h3 / 2
    obtain ⟨M, -, hM⟩ := (X.K.wtOps K n π).2.2.2.1.1 ra v.1.embedding
    have W := (X.K.wtOps K n π).1 v.1.embedding
    have cd := congrArg Multiset.card hM
    rw [W.1, pz, Multiset.card_map, Multiset.card_map, W.2.1] at cd
    have h4 := congrArg Multiset.sum hM
    rw [W.1, pE] at h4
    simp only [pz, Multiset.sum_map_add, Multiset.sum_map_div, u0, Multiset.map_const', Multiset.sum_replicate,
      ← cd] at h4
    obtain ⟨m, hm⟩ := hn
    have k0 : ((π.parC v).map (·.1)).sum = 2 * (M.sum + n * m) := by
      refine Int.cast_injective (α := ℂ) ?_
      rw [Int.cast_multiset_sum, Multiset.map_map]
      push_cast
      rw [nsmul_eq_mul] at h4
      have : (n : ℂ) = 2 * m + 1 := by exact_mod_cast hm
      simp only [Function.comp]
      linear_combination 2 * h4 + n * this
    refine ⟨M.sum + n * m, fun y => Units.ext ?_⟩
    rw [← hecke_det_complexInclusion, ((X.B.locInf _ n π).2 v).2.2.2 ω c, k0, u0, chC, mul_zero, Complex.cpow_zero, mul_one,
      _root_.zpow_mul]
    simp only [Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val, unitsConj_val]
    congr 1
    rw [zpow_two, div_mul_div_comm, ← sq (‖(y : ℂ)‖ : ℂ), ← Complex.mul_conj', mul_div_mul_left _ _ y.ne_zero]
  choose a ha using key
  obtain ⟨ψ, -, p1, p2, -⟩ := exists_cm (K := K) a
  obtain ⟨r, r0, hr⟩ := fin_order (ω.mul (ψ.pow (-1))) fun y => by
    have e : (y, (1 : (FiniteAdeles₄ K)ˣ)) = ∏ w, iC w (y.2 w) :=
      Prod.ext (Prod.ext (funext isEmptyElim) (funext fun v => by
        simp [Prod.fst_prod, Prod.snd_prod, iC, Pi.mulSingle_apply])) (by simp [Prod.snd_prod, iC])
    show ω.χ _ * ψ.χ _ ^ (-1 : ℤ) = 1
    rw [_root_.zpow_neg_one, mul_inv_eq_one, p2, e, map_prod]
    exact Finset.prod_congr rfl fun v _ => ha v _
  refine ⟨_, r, r0, hr, ?_⟩
  rw [← Cusp.dual_dual ((π.tw _).cj _), cusp_conj_twist, dual_tw, e, tw_tw]
  congr 2
  refine Hecke.ext' fun x => congrArg Units.val ?_
  have h : ω.χ (cjI (cc0 K) x) ^ (-1 : ℤ) = ω.χ x * μ.χ x ^ (n : ℤ) := congrArg (fun η => η.χ x) cu
  show μ.χ x * (ω.χ (cjI (cc0 K) x) * ψ.χ (cjI (cc0 K) x) ^ (-1 : ℤ)) ^ (-1 : ℤ) = ω.χ x * ψ.χ x ^ (-1 : ℤ)
  rw [mul_zpow, h, odd_pow hn (h2 x), p1, ← mul_assoc, mul_left_comm (μ.χ x), ← pow_two, h2]; simp
end
theorem exists_artinCharacter_of_finite_order (W : WeilGroupTheorems) {k : Fld} [NumberField k] (κ : Hecke k) {r : ℕ} (r0 : 0 < r) (h : ∀ x, κ.χ x ^ r = 1) :
    ∃ (χ : Gal k →* ℂˣ) (N : Fld), FiniteDimensional ℚ N ∧ (∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) ∧ IsArt χ κ := by
  have : NeZero r := ⟨r0.ne'⟩
  have fin : (κ.χ.range : Set ℂˣ).Finite :=
    (show Set.Finite (rootsOfUnity r ℂ : Set ℂˣ) from inferInstanceAs (Finite (rootsOfUnity r ℂ))).subset (by rintro _ ⟨x, rfl⟩; exact h x)
  have : Finite κ.χ.range := fin
  obtain ⟨χ, N, a, b, c⟩ := W.hecke.surj k ℂˣ κ.χ (by
    have := ((fin.subset (Set.sdiff_subset (t := {1}))).isClosed.preimage κ.cont).isOpen_compl
    convert this using 1
    ext x; simp) (Subgroup.finiteIndex_ker _) κ.triv
  exact ⟨χ, N, a, b, fun x => by rw [c]⟩
end AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {n l : ℕ} [Fact l.Prime]
theorem odd_zero (hn : 0 < n) {k} {r : Rep n (Ql l)} : PolOddE k 0 r ↔ PolOdd k r := by
  simp only [PolOddE, PolOdd, sub_zero, ← Nat.cast_pred hn, zpow_natCast]
theorem dd {K : Type} [Field K] [NumberField K] {π π' : Cusp K (Fin n)} (h : π.dual = π') : π = π'.dual := by
  rw [← h, Cusp.dual_dual]
variable (X : SolubleAutomorphy)
include X
theorem star_cm (hn : 0 < n) {k : Fld} [NumberField k] [IsCMField k] {c : G} (hc : ∀ a, (cc0 k a : Qb) = c a)
    (π : Cusp k (Fin n)) : IsConjugateDualTwist k c (n - 1 - (0 : ℤ)) (FC.sat ⟨k, inferInstance, π⟩)
      (FC.sat ⟨k, inferInstance, (π.cj (cc0 k)).dual⟩) :=
  ((X.K.satOps n k inferInstance _).1.and ((X.K.satOps n k inferInstance π).2.2.1 c _ hc)).mono fun Q _ h => by
    rw [h.1, h.2, sub_zero, ← Nat.cast_pred hn, zpow_natCast]
theorem star_tr (hn : 0 < n) {k : Fld} [NumberField k] {c : G} (hc : c ∈ Gal k) (e : ℤ)
    (π : Cusp k (Fin n)) : IsConjugateDualTwist k c (n - 1 - e) (FC.sat ⟨k, inferInstance, π⟩)
      (FC.sat ⟨k, inferInstance, π.dual.twAbs e⟩) :=
  (((X.K.satOps n k inferInstance π).1.and ((X.K.satOps n k inferInstance π.dual).2.1 e)).and
    (sat_inv X ⟨k, inferInstance, π⟩ hc)).mono fun Q hQ h => by
    rw [← Complex.ofReal_intCast, h.1.2, h.1.1, h.2, Multiset.map_map]
    refine Multiset.map_congr rfl fun a _ => ?_
    rw [Function.comp, Complex.ofReal_intCast, ← Int.cast_neg, Complex.cpow_intCast, ← zpow_natCast, Nat.cast_pred hn,
      mul_assoc, ← zpow_add₀ (q_ne X.W.weil inferInstance hQ), sub_eq_add_neg _ e]
theorem star_eq {k : Fld} [NumberField k] {c a} {π π₁ : Cusp k (Fin n)}
    (h : IsConjugateDualTwist k c a (FC.sat ⟨k, inferInstance, π⟩) (FC.sat ⟨k, inferInstance, π₁⟩))
    (h' : IsConjugateDualTwist k c a (FC.sat ⟨k, inferInstance, π⟩) (FC.sat ⟨k, inferInstance, π⟩)) : π₁ = π :=
  X.K.satSMO n k inferInstance _ _ ((ForAlmostAllPrimes₂.and h h').mono fun _ _ e => e.1.trans e.2.symm)
theorem desc {k k' : Fld} [NumberField k] [NumberField k'] (hn : 0 < n) {c : G} {a : ℤ}
    (star : Cusp k (Fin n) → Cusp k (Fin n))
    (h1 : ∀ π, IsConjugateDualTwist k c a (FC.sat ⟨k, inferInstance, π⟩) (FC.sat ⟨k, inferInstance, star π⟩))
    (h2 : ∀ π, π.IsRegularAlgebraic → star π = π → Gd ⟨k, inferInstance, π⟩)
    (h3 : ∀ π (μ : Hecke k), π.IsRegularAlgebraic → (∀ x, μ.χ x ^ 2 = 1) → star π = π.tw μ →
      ∃ (κ : Hecke k) (r : ℕ), 0 < r ∧ (∀ x, κ.χ x ^ r = 1) ∧ star (π.tw κ) = π.tw κ)
    (n1 : GaloisRepresentationBasics.Tr c k k) (n2 : GaloisRepresentationBasics.Tr c k' k') (ab : ∀ g ∈ Gal k, c * g * c⁻¹ * g⁻¹ ∈ Gal k')
    {d s σ η} {π : Cusp k (Fin n)} {π' : Cusp k' (Fin n)} (hd : d.Prime) (C : CycExt k k' d s σ η) (ra : π.IsRegularAlgebraic)
    (e : π'.cj σ = π') (w : WBC ⟨k, inferInstance, π⟩ ⟨k', inferInstance, π'⟩)
    (du : IsConjugateDualTwist k' c a (FC.sat ⟨k', inferInstance, π'⟩) (FC.sat ⟨k', inferInstance, π'⟩)) :
    ∃ (χ : Gal k →* ℂˣ) (κ : Hecke k) (N : Fld), FiniteDimensional ℚ N ∧ (∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) ∧
      IsArt χ κ ∧ Gd ⟨k, inferInstance, π.tw κ⟩ := by
  have fd : FiniteDimensional ℚ k := inferInstance
  have fd' : FiniteDimensional ℚ k' := inferInstance
  have w1 := (((X.K.satOps n k fd π).2.2.2.2.2 _).1 w).2
  obtain ⟨i, hi⟩ := fibre X C hd hn e w (π₂ := star π) (((X.K.satOps n k fd _).2.2.2.2.2 _).2 ⟨C.le,
    ((ForAlmostAllPrimes₂.and du (h1 π)).and (w1.smul c)).mono fun Q hQ h => by
      rw [h.1.1, h.1.2, h.2, Multiset.map_map, Multiset.map_map, relativeResidueDegree₂, relativeResidueDegree₂, n1.qq, n2.qq]
      refine Multiset.map_congr rfl fun z _ => ?_
      simp only [Function.comp, mul_pow, inv_pow]
      rw [← relativeResidueDegree₂, residueCard_eq_pow_residueDegree₂ X.K X.W.weil fd fd' C.le hQ, Nat.cast_pow, ← zpow_natCast (_ ^ a), ← _root_.zpow_mul,
        ← zpow_natCast (GaloisComparison.qq _ _ : ℂ), ← _root_.zpow_mul, mul_comm a]⟩)
  obtain ⟨χ, kχ, aχ⟩ := C.eta
  have t : ∀ g : Gal k, (g : G) ∈ Gal k' → χ g = 1 := fun g => (kχ g).2
  have pw : ∀ g, χ g ^ d = 1 := fun g => by
    obtain ⟨ξ, x1, -⟩ := C.hom
    rw [← map_pow, kχ, ← x1, map_pow, ← ofAdd_toAdd (ξ g), ← ofAdd_nsmul]; simp
  have pη := aχ.pow (cont_fin fd' t) d pw
  have pz : ∀ (j : ℤ) x, (η.pow j).χ x ^ d = 1 := fun j x => by
    show (η.χ x ^ j) ^ d = 1
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, pη, _root_.one_zpow]
  rcases hd.eq_two_or_odd' with rfl | ⟨m, hm⟩
  · obtain ⟨κ, r, r0, hr, e⟩ := h3 π _ ra (pz i) hi
    obtain ⟨χ', N, a1, a2, a3⟩ := exists_artinCharacter_of_finite_order X.W κ r0 hr
    exact ⟨χ', κ, N, a1, a2, a3, h2 _ (regularAlgebraic_twist_finite_order X.K ra r0 hr) e⟩
  · have tj : ∀ (j : ℤ) (g : Gal k), (g : G) ∈ Gal k' → (χ ^ j) g = 1 := fun j g hg => by simp [t g hg]
    have S := fun j : ℤ => (X.K.satOps n k fd π).2.2.2.1 _ _ _ fd' (tj j) (isArtinCharacter_zpow fd' t aχ j)
    refine ⟨_, _, k', fd', tj (i * (m + 1)), isArtinCharacter_zpow fd' t aχ _, h2 _ (regularAlgebraic_twist_finite_order X.K ra hd.pos (pz _)) (star_eq X (h1 _) ?_)⟩
    have d1 := h1 π
    rw [hi] at d1
    refine (((S (i * (m + 1))).and ((S (i * (m + 1))).smul c)).and ((S i).and d1)).mono fun Q hQ h => ?_
    have fr := frob_inv X.W.weil (ptP k fd Q hQ)
    generalize (Phi _ _)⁻¹ = φ at fr
    have e1 : χ ⟨c * φ * c⁻¹, (n1 φ).1 fr.1⟩ = χ ⟨φ, fr.1⟩ := by
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul]; exact t _ (ab φ fr.1)
    rw [h.1.1 ⟨φ, fr.1⟩ fr, h.1.2 ⟨_, (n1 φ).1 fr.1⟩ (frob_conj (satRes X.W) fd n1 hQ fr)]
    have e2 := congrArg (Multiset.map (· * (((χ ^ (i * (m + 1) : ℤ)) ⟨φ, fr.1⟩ : ℂˣ) : ℂ)))
      ((h.2.1 ⟨φ, fr.1⟩ fr).symm.trans h.2.2)
    simp only [Multiset.map_map, Function.comp, MonoidHom.zpow_apply, map_inv, e1] at e2 ⊢
    refine (Multiset.map_congr rfl fun z _ => ?_).trans (e2.trans (Multiset.map_congr rfl fun z _ => by
      simp only [Units.val_inv_eq_inv_val, mul_inv, inv_inv]; ring))
    have := pw ⟨φ, fr.1⟩
    generalize χ ⟨φ, fr.1⟩ = u at this
    rw [mul_assoc, ← Units.val_mul, ← _root_.zpow_neg, ← _root_.zpow_neg, ← _root_.zpow_add,
      show -(i : ℤ) + i * (m + 1) = -(i * (m + 1)) + (d : ℕ) * i by rw [hm]; push_cast; ring, _root_.zpow_add,
      _root_.zpow_mul u d, zpow_natCast u d, this, _root_.one_zpow, mul_one]
theorem aut_cm (hn : 0 < n) {F E₀ : Fld} (hF : TR F) (hE : ImaginaryQuadratic E₀) {ι : Ql l ≃+* ℂ} {R : Rep n (Ql l)}
    (hR : IsRepQ (Gal (F ⊔ E₀)) R) (ss : IsSemisimpleOn₂ (Gal (F ⊔ E₀)) R) (p : PolOddE (F ⊔ E₀) 0 R) :
    Aut (F ⊔ E₀) ι R ↔ AutW (F ⊔ E₀) ι R := by
  obtain ⟨fd, _, cm, h1, ⟨c, hc⟩, -, -, h2⟩ := X.K.cmf F E₀ hF hE
  refine ⟨fun ⟨π, hk, q, e⟩ => ⟨π, hk, (racsdc_of_pol X.K hF hE hk q).2.1,
    hk ▸ fr_of_iso X hn (.inl q) (hk ▸ e)⟩, fun h => ?_⟩
  obtain ⟨π, ra, f⟩ := h.elim
  obtain ⟨c1, c2, c3⟩ := h1 c hc
  have := star_eq X (star_cm X hn (h2 c c1 c2) π) (conjugateDualTwist_of_polarized X fd hR f hc c3 (conj_gal X.K hF hE c1) p)
  have rc : FC.Pol ⟨_, fd, π⟩ := .inl ⟨cm, ra, dd this⟩
  exact ⟨_, rfl, rc, iso_r X hn (.inl rc) hR ss f⟩
omit X in
theorem complexConj_mem_gal_of_totallyReal₃ {F : Fld} (hF : TR F) {c} (hc : IsCx c) : c ∈ Gal F ∧ c * c = 1 := by
  obtain ⟨φ, h⟩ := hc
  have := hF.2
  exact ⟨mem_Gal.2 fun x hx => φ.injective ((h x).trans (RingHom.congr_fun (InfinitePlace.isReal_mk_iff.1
    (IsTotallyReal.isReal (.mk (φ.comp (algebraMap F Qb))))) ⟨x, hx⟩)), by ext z; exact φ.injective (by simp [h])⟩
omit X in
theorem tr_self {k : Fld} {c} (hc : c ∈ Gal k) : GaloisRepresentationBasics.Tr c k k := fun g => by
  rw [mul_mem_cancel_right (inv_mem hc), mul_mem_cancel_left hc]
omit X in
theorem exists_isComplexConjugation₃ : ∃ c, IsCx c :=
  (exists_complexConj_of_embedding (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := ℂ)).toRingHom).imp fun _ h => ⟨_, h⟩
theorem aut_tr (hn : 0 < n) {F : Fld} (hF : TR F) {e} {ι : Ql l ≃+* ℂ} {R : Rep n (Ql l)}
    (hR : IsRepQ (Gal F) R) (ss : IsSemisimpleOn₂ (Gal F) R) (p : PolOddE F e R) : IsAutomorphicTotallyReal F e ι R ↔ AutW F ι R := by
  refine ⟨fun ⟨π, hk, q, e⟩ => ⟨π, hk, q.2.1, hk ▸ fr_of_iso X hn (.inr ⟨_, q⟩) (hk ▸ e)⟩, fun h => ?_⟩
  have : NumberField F := { to_finiteDimensional := hF.1 }
  obtain ⟨π, ra, f⟩ := h.elim
  obtain ⟨c, hc⟩ := exists_isComplexConjugation₃
  obtain ⟨c1, c3⟩ := complexConj_mem_gal_of_totallyReal₃ hF hc
  have rc : FC.RegularAlgebraicEssSelfDual ⟨_, hF.1, π⟩ e :=
    ⟨hF.2, ra, star_eq X (star_tr X hn c1 e π) (conjugateDualTwist_of_polarized X hF.1 hR f hc c3 (tr_self c1) p)⟩
  exact ⟨_, rfl, rc, iso_r X hn (.inr ⟨_, rc⟩) hR ss f⟩
omit X in
theorem polarizedOdd_mono {k k' e} {R : Rep n (Ql l)} (p : PolOddE k e R) (h : k ≤ k') : PolOddE k' e R := fun c hc =>
  (p c hc).imp fun _ p => ⟨p.1, p.2.1, fun g hg => p.2.2 g (gal_anti h hg)⟩
theorem _root_.AutomorphicRepresentationsGL.automorphy_soluble_descent_odd : AutomorphySolubleDescentOdd := fun n F F' l _ ι R hn hF hF' S => by
  obtain ⟨c, hc⟩ := exists_isComplexConjugation₃
  refine ⟨fun E₀ hE r p i => ?_, fun e r p i => ?_⟩
  · have le := sup_le_sup_right S.1 E₀
    replace p := (odd_zero hn.pos).2 p
    rw [aut_cm X hn.pos hF hE (isRep_genericFibre r) (semisimple_of_irreducible₈ (i.mono (gal_anti le))) p,
      aut_cm X hn.pos hF' hE ((isRep_genericFibre r).mono (gal_anti le)) (semisimple_of_irreducible₈ i) (polarizedOdd_mono p le)]
    refine tower (Q := fun F => AutW (F ⊔ E₀) ι (gen R)) _ F rfl S fun d F₁ F₂ a b s => ?_
    have t2 := hF'.of_le b
    have t1 := t2.of_le s.2.1
    obtain ⟨f1, _, cm, h1, -, -, -, h2⟩ := X.K.cmf F₁ E₀ t1 hE
    obtain ⟨f2, _, -, h3, -⟩ := X.K.cmf F₂ E₀ t2 hE
    have s' := s.sup X.K t2 hE
    have r1 := (isRep_genericFibre r).mono (gal_anti (sup_le_sup_right a E₀))
    have i2 := i.mono (gal_anti (sup_le_sup_right b E₀))
    obtain ⟨c1, c2, c3⟩ := h1 c hc
    have n2 := conj_gal X.K t2 hE (h3 c hc).1
    have st := star_cm X hn.pos (h2 c c1 c2)
    refine ⟨up X hn.pos f1 f2 s' r1 i2, down X hn.pos s' r1 i2 fun _ σ η π π' C ra e w f =>
      desc X (k := F₁ ⊔ E₀) hn.pos (fun π => (π.cj (cc0 ↥(F₁ ⊔ E₀))).dual) st
        (fun π ra e => .inl (.inl ⟨cm, ra, dd e⟩))
        (fun π μ ra h e => (quad_cm X hn ra h e).imp fun κ h => h.imp fun r h =>
          ⟨h.1, h.2.1, (dd h.2.2.symm).symm⟩) (conj_gal X.K t1 hE c1) n2 (fun g hg => ?_) s.1 C ra e w
        (conjugateDualTwist_of_polarized X f2 (r1.mono (gal_anti s'.2.1)) f hc c3 n2
          (polarizedOdd_mono p (sup_le_sup_right (a.trans s.2.1) _)))⟩
    have g1 := Gal_sup_le_left hg
    refine mem_Gal_sup.2 ⟨?_, mul_mem (Gal_sup_le_right ((conj_gal X.K t1 hE c1 g).1 hg))
      (inv_mem (Gal_sup_le_right hg))⟩
    obtain ⟨-, -, ξ, -, x1, x2, -⟩ := s
    rw [← x2 _ (mul_mem (mul_mem (mul_mem c1 g1) (inv_mem c1)) (inv_mem g1)),
      x1 _ (mul_mem (mul_mem c1 g1) (inv_mem c1)) _ (inv_mem g1), x1 _ (mul_mem c1 g1) _ (inv_mem c1), x1 _ c1 _ g1,
      x1.inv c1, x1.inv g1, mul_inv_cancel_comm, mul_inv_cancel]
  · rw [aut_tr X hn.pos hF (isRep_genericFibre r) (semisimple_of_irreducible₈ (i.mono (gal_anti S.1))) p,
      aut_tr X hn.pos hF' ((isRep_genericFibre r).mono (gal_anti S.1)) (semisimple_of_irreducible₈ i) (polarizedOdd_mono p S.1)]
    refine tower (Q := fun F => AutW F ι (gen R)) _ F rfl S fun d F₁ F₂ a b s => ?_
    have t2 := hF'.of_le b
    have t1 := t2.of_le s.2.1
    have : NumberField F₁ := { to_finiteDimensional := t1.1 }
    have : NumberField F₂ := { to_finiteDimensional := t2.1 }
    have r1 := (isRep_genericFibre r).mono (gal_anti a)
    have i2 := i.mono (gal_anti b)
    obtain ⟨c2, c3⟩ := complexConj_mem_gal_of_totallyReal₃ t2 hc
    have c1 := gal_anti s.2.1 c2
    refine ⟨up X hn.pos t1.1 t2.1 s r1 i2, down X hn.pos s r1 i2 fun _ σ η π π' C ra e' w f =>
      desc X hn.pos (fun π => π.dual.twAbs e) (star_tr X hn.pos c1 e) (fun π ra h => .inr ⟨e, t1.2, ra, h⟩)
        (fun π μ ra h e => (quad_tr hn h e).imp fun κ h => ⟨4, four_pos, h⟩) (tr_self c1) (tr_self c2)
        (fun g hg => ?_) s.1 C ra e' w
        (conjugateDualTwist_of_polarized X t2.1 (r1.mono (gal_anti s.2.1)) f hc c3 (tr_self c2) (polarizedOdd_mono p (a.trans s.2.1)))⟩
    obtain ⟨χ, k, -⟩ := C.eta
    simpa [mul_assoc] using mul_mem c2 (ker_norm χ k (gal_anti C.le) g hg _ (inv_mem c2))
end AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
end
end
