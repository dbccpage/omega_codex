import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsLattice
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsIsogeny
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.InductionInStages
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
open Function
variable {p N M : ℕ} [Fact p.Prime] {K R R' H : Type} [Group H] [Field K] [NumberField K] [CommRing R] [CommRing R'] (X : Side p K) {S T Q : Set (Pl K)}

theorem lin_apply {V V' : Rep.{0} R H} (f : V →ₗ[R] V') (h : ∀ g v, f (V.ρ g v) = V'.ρ g (f v)) : ⇑(lin V V' f).hom = f := by
  have e : ∃ φ : V ⟶ V', ⇑φ.hom = f := ⟨Rep.ofHom ⟨f, fun g => LinearMap.ext (h g)⟩, rfl⟩
  rw [lin, dif_pos e, e.choose_spec]
theorem IsMod.tensor {V V' : Rep.{0} R (GA K N)} (h : IsMod T V) (h' : IsMod Q V') (le : T ∪ Q ⊆ S) : IsMod S (V ⊗ V') := Par.isMod_tensor h h' le
theorem isMod_lat (fin : Q.Finite) : IsMod Q (lat N R Q) := Par.isMod_lat
theorem isSmoothRep_ind (𝔅 : Set (GA K N × H × R)) (V) : IsSmoothRep ((ind 𝔅).obj V) := Par.isSmoothRep_ind_obj
theorem IsCompactOpenSubgroupAt.isMod {J : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt T J) {W : Rep.{0} R J} (sm : IsSmoothRep W) [Module.Free R W] : IsMod T ((compactInductionFunctor R T J).obj W) := by
  obtain ⟨C, e⟩ := Par.exists_sum h
  exact Par.isMod_ind (fun f => Par.apply_part (by simp [part_part, Lc.part_empty]) f.2) (.of_equiv (e R W sm).choose.symm)

theorem IsCompactOpenSubgroupAt.exists_sum {J : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt T J) : ∃ C : Set (GA K N), ∀ (R : Type) [CommRing R] (W : Rep.{0} R J), IsSmoothRep W →
    ∃ e : (compactInductionFunctor R T J).obj W ≃ₗ[R] C →₀ W, ∀ f c, e f c = f.1 c := Par.exists_sum h

theorem exists_section (fin : T.Finite) (B : Blk N M K) (le : B.V ⊆ T) : ∃ C : Set (GA K N), IsCompact C ∧
    ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (δ : Fin N → _ →* Rˣ), IsNilpotent (p : R) → (∀ i, IsLocallyConstant (δ i ∘ part T)) → ∀ V, IsSmoothRep V →
      ∃ e : (par X T δ B).obj V ≃ₗ[R] LocallyConstant C V, ∀ f c, e f c = f.1 c := (Par.exists_sec X fin le).imp fun _ h => ⟨h.compact, h.equiv⟩

section
variable [Algebra ℤ_[p] R] [Algebra ℤ_[p] R'] {δ : Fin N → (Af K)ˣ →* Rˣ} (fin : T.Finite) (nil : IsNilpotent (p : R))
  (sm : ∀ i, IsLocallyConstant (δ i ∘ part T)) {B : Blk N M K}
include fin nil sm

theorem isMod_ps : IsMod T (ps X T δ) := by
  have := (Par.isMod_par (B := Par.noBlk N K) X fin nil sm (Set.empty_subset _) Par.isSm_trivial_rep).free
  exact Par.isMod_ind (fun f => ((Par.mem_ps fin).1 f.2).off) (.of_equiv (Par.psEquiv X T δ).symm)
theorem isMod_par (le : B.V ⊆ T) {V} (h : IsMod B.V V) : IsMod T ((par X T δ B).obj V) := have := h.free; Par.isMod_par X fin nil sm le h.smooth
theorem par_exact (le : B.V ⊆ T) {U V W : Rep.{0} R (GA K M)} (f : U ⟶ V) (g : V ⟶ W) (hU : IsSmoothRep U) (hV : IsSmoothRep V) (e : Exact f.hom g.hom) :
    Exact ((par X T δ B).map f).hom ((par X T δ B).map g).hom := Par.par_exact X fin nil sm le f g hU hV e

theorem ps_split (le : Q ⊆ T) : ∃ e : ps X (T \ Q) δ ⊗ ps X Q δ ≅ ps X T δ, ∀ f g a, (e.hom.hom (f ⊗ₜ g)).1 a = f.1 a * g.1 a := by
  let i (T) : ps X T δ ≅ (par X T δ (Par.noBlk N K)).obj (.trivial R _ R) := Rep.mkIso (.mk (Par.psEquiv X T δ) fun _ => rfl)
  obtain ⟨e, h⟩ := Par.split (B := Par.noBlk N K) X (.trivial R _ R) fin nil sm le (Set.empty_subset _)
  exact ⟨whiskerRightIso (i _) _ ≪≫ e ≪≫ (i T).symm, fun f g a => (h (Par.psEquiv X _ δ f) g a).trans (mul_comm (G := R) _ _)⟩

theorem par_split (le : Q ⊆ T) (hB : B.V ⊆ T \ Q) : ∃ e : par X (T \ Q) δ B ⋙ tensorRight (ps X Q δ) ≅ par X T δ B,
    ∀ V (f : (par X (T \ Q) δ B).obj V) (g : ps X Q δ) a, ((e.hom.app V).hom (f ⊗ₜ g)).1 a = g.1 a • f.1 a := by
  choose e h using fun V => Par.split X V fin nil sm le hB
  refine ⟨NatIso.ofComponents e fun {V V'} φ => ?_, h⟩
  ext : 2
  refine TensorProduct.ext' fun f g => Subtype.ext (funext fun a => ?_)
  exact (h V' (indMap _ φ f) g a).trans ((congrArg φ.hom (h V f g a)).trans (map_smul φ.hom _ _)).symm

theorem par_ps (le : B.V ⊆ T) {δ' : Fin M → (Af K)ˣ →* Rˣ} (h : ∀ v ∈ B.V, ∀ i a, δ' i (part {v} a) = δ (B.idx v i) (part {v} a)) :
    ∃ e : (par X T δ B).obj (ps X B.V δ') ≅ ps X T δ, ∀ f a, (e.hom.hom f).1 a = (f.1 a).1 1 := Par.par_ps X fin nil le h

theorem par_whole {B : Blk N N K} (le : B.V ⊆ T) {V} (h : IsAt B.V V) :
    ∃ e : V ⊗ ps X (T \ B.V) δ ≅ (par X T δ B).obj V, ∀ v g a, (e.hom.hom (v ⊗ₜ g)).1 a = g.1 a • V.ρ a⁻¹ v := by
  have eq : T \ (T \ B.V) = B.V := sdiff_sdiff_eq_self le
  obtain ⟨i, k⟩ := Par.par_self (δ := δ) X (fin.subset sdiff_le) eq h.1 h.2
  obtain ⟨e, h⟩ := Par.split X V fin nil sm sdiff_le eq.ge
  exact ⟨whiskerRightIso i _ ≪≫ e, fun v g a => (h (i.hom.hom v) g a).trans (by rw [k])⟩

variable (φ : R →+* R') {δ' : Fin N → (Af K)ˣ →* R'ˣ} (e : ∀ i a, δ' i (part T a) = φ (δ i (part T a)))
include e

theorem principalSeries_baseChange : ∃ w : Semi φ (ps X T δ) (ps X T δ'), IsBC w.f ∧ ∀ f a, (w.f f).1 a = φ (f.1 a) := by
  obtain ⟨w, bc, k⟩ := Par.exists_parabolicInduction_baseChange (B := Par.noBlk N K) (V' := .trivial R' _ R') X fin nil sm (Set.empty_subset _) φ e Par.isSm_trivial_rep ⟨φ.toSemilinearMap, fun _ _ => rfl⟩
  obtain ⟨w, bc, k⟩ : ∃ w : indSub (psRel X T δ) (.trivial R Unit R) →ₛₗ[φ] indSub (psRel X T δ') (.trivial R' Unit R'), IsBC w ∧ ∀ f a, (w f).1 a = φ (f.1 a) := by
    rw [Par.ps_eq, Par.ps_eq]
    exact ⟨w.f, bc ⟨Unit, .singleton _ R, .singleton _ R', by simp⟩, k⟩
  exact ⟨⟨w, fun g f => Subtype.ext (funext fun a => (k _ a).trans (k f (g⁻¹ * a)).symm)⟩, bc, k⟩
theorem parabolicInduction_baseChange (le : B.V ⊆ T) {V V'} (h : IsSmoothRep V) (w : Semi φ V V') :
    ∃ w' : Semi φ ((par X T δ B).obj V) ((par X T δ' B).obj V'), (IsBC w.f → IsBC w'.f) ∧ ∀ f a, (w'.f f).1 a = w.f (f.1 a) := Par.exists_parabolicInduction_baseChange X fin nil sm le φ e h w
end

theorem Oper.of_apply {T : ∀ C : X.Coef N R S, Module.End R (C.sys (cong p K N)).Ch} (hom : ∀ C, Ch.IsHom 0 (T C)) (nat : IsNat T) (C) :
    (Oper.of X S T).1 C = Ch.IsDifferentialGraded.toHom _ _ (T C) := by rw [← toHom_chainMap, chainMap_of hom nat]

theorem Oper.null_of {T T' : ∀ C : X.Coef N R S, Module.End R (C.sys (cong p K N)).Ch} (hom : ∀ C, Ch.IsHom 0 (T C) ∧ Ch.IsHom 0 (T' C))
    (nat : IsNat T) (nat' : IsNat T') (h : NatHtpy T T') : (Oper.of X S T - Oper.of X S T').Null := by
  rwa [null_sub, chainMap_of (fun C => (hom C).1) nat, chainMap_of (fun C => (hom C).2) nat']

theorem Oper.exists_null : ∃ I : TwoSidedIdeal (Oper N R X S), ∀ T, T ∈ I ↔ T.Null := ⟨nulls N R X S, fun _ => TwoSidedIdeal.mem_mk' ..⟩

theorem Oper.hecke_apply (lev : IsLev p S) {v} (hv : v ∉ S) (i) (C : X.Coef N R S) :
    (Oper.hecke X S v i).1 C = Ch.IsDifferentialGraded.toHom _ _ (ArtinAllFields.Cx.hecke v i _) := by rw [← toHom_chainMap, ch_hecke_eq_hecke_sy lev hv]
theorem Oper.hecke_comm (lev : IsLev p S) (v w i j) : Commute (Oper.hecke X S v i : Oper N R X S) (Oper.hecke X S w j) := ExactFreeChains.hecke_comm lev v w i j

section
variable (lev : IsLev p S) (φ : R →+* R') (lev' : IsLev p T) (le : T ⊆ S)
include lev lev' le
theorem Oper.over_iff (Z : Oper N R X S) (Z' : Oper N R' X T) : Z.Over φ Z' ↔ Z.push φ T = Z' := 
  (over_iff_chainMap_over φ Z).trans ⟨push_eq φ le Z, fun e => e ▸ ov_ch_push_ch φ le Z⟩
theorem Oper.exists_push : ∃ f : Oper N R X S →+* Oper N R' X T, (∀ Z, f Z = Z.push φ T) ∧ (∀ r, f (algebraMap R _ r) = algebraMap R' _ (φ r)) ∧
    (∀ Z, Z.Null → (f Z).Null) ∧ ∀ v ∉ S, ∀ i, f (Oper.hecke X S v i) = Oper.hecke X T v i := 
  ⟨pushHom φ le, fun _ => rfl, push_algebraMap φ le, push_null φ le, push_hecke φ le lev lev'⟩
end

variable {A : Set (Pos K)}

theorem chains_ind (lev : IsLev p S) {𝔅 : Set (GA K N × H × R)} (off : ∀ b, (part Sᶜ b, 1, 1) ∈ 𝔅) (hA : A = ∅ ∨ A = .univ) :
    ∃ e : ind 𝔅 ⋙ chains X S (idRel N R S) A ≅ chains X S 𝔅 A,
      Carries e.hom (fun Z : Oper N R X S => Functor.whiskerLeft _ (Z.nat _ A)) fun Z => Z.nat 𝔅 A := ExactFreeChains.chains_ind X off hA

theorem chains_lat (lev : IsLev p S) (lev' : IsLev p T) (le : T ⊆ S) (hA : A = ∅ ∨ A = .univ) :
    ∃ e : ∀ V, IsAt T V → ((chains X S (idRel N R S) A).obj (V ⊗ lat N R (S \ T)) ≅ (chains X T (idRel N R T) A).obj V), ∀ V h,
      (∀ V' h' (f : V ⟶ V'), (chains X S _ A).map (f ▷ _) ≫ (e V' h').hom = (e V h).hom ≫ (chains X T _ A).map f) ∧
      (Carries (e V h).hom (fun Z : Oper N R X S => (Z.nat _ A).app _) fun Z => ((Z.push (.id R) T).nat _ A).app V) ∧
      ∀ w ∈ S \ T, Carries (e V h).hom
        (fun i : Fin N => ((-1) ^ (i.1 + 1) * Ideal.absNorm w.asIdeal ^ (i.1 + 1).choose 2 : ℤ) • (chains X S _ A).map (V ◁ latticeHecke N R _ w i))
        fun i => ((Oper.hecke X T w (i + 1)).nat _ A).app V := 
  ⟨fun V h => (ExactFreeChains.same_lat X V lev' le hA h).iso, fun V h => ⟨ExactFreeChains.lat_nat X V lev' le hA h, (ExactFreeChains.same_lat X V lev' le hA h).carries_push le (ExactFreeChains.isSupp_of X hA),
    fun _ hw i => ((chains X S (idRel N R S) A).map_zsmul.symm =≫ _).trans (ExactFreeChains.lat_hecke X V i lev' le hA h hw)⟩⟩

theorem isEx_id [IsSt p R] (lev : IsLev p S) (hA : A = ∅ ∨ A = .univ) : IsEx S (chains X S (idRel N R S) A) := ExactFreeChains.isEx_id X
theorem isEx_par [IsSt p R] [Algebra ℤ_[p] R] {δ : Fin N → (Af K)ˣ →* Rˣ} (h : IsChar p S δ) {B : Blk N M K} (le : B.V ⊆ S) (hA : X.IsSupp S A) (inv : B.Inv X A) :
    IsEx B.V (chains X S (parRel X S δ B) A) := 
  ExactFreeChains.isEx X (ExactFreeChains.off_par X δ B) (fun _ ⟨_, _, e⟩ => ⟨_, e.symm⟩) (fun _ m => (isMod_par X h.lev.finite h.nil h.smooth le m).free)
    fun f g a b _ => par_exact X h.lev.finite h.nil h.smooth le f g a.1 b.1

theorem IsEx.isog {Φ : Rep.{0} R (GA K M) ⥤ ArtinAllFields.OperatorCalculus.Cx R} [Φ.Additive] (h : IsEx T Φ) {b} {V V' : RepCochainComplex R (GA K M)} (bd : Within b V) (bd' : Within b V')
    (md : ∀ i, IsMod T (V.X i) ∧ IsMod T (V'.X i)) {f : V ⟶ V'} {u : R} (q : IsIsogenyQuasiIsoUpToScalar u f) : Isog (u ^ (4 * b + 4)) ((tot Φ).map f) := ExactFreeChains.isog h bd bd' md q

end ArtinAllFields.EF.Sh
