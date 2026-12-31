import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Family.Tangent
import Gln.ArtinConjecture.AllFields.GaloisPoints.Coincidences.TangentDimensionDrop
import Gln.ArtinConjecture.AllFields.GaloisPoints.Semicontinuity
import Gln.ArtinConjecture.AllFields.GaloisPoints.TorusMap
import Gln.ArtinConjecture.AllFields.GaloisPoints.InitialPointDefs
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
namespace ArtinAllFields.EisensteinContinuation₃.CollisionDescent
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Module Iwasawa
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {b : Frame F}
  {A k ι κ : Type} [CommRing A] [Field k] [Algebra A k] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem null_mono (B : Matrix ι ι A) {y z : Point A} (le : y.ker ≤ z.ker) :
    finrank y.k (LinearMap.ker (B.map y.f).mulVecLin) ≤ finrank z.k (LinearMap.ker (B.map z.f).mulVecLin) := by
  have e (z : Point A) : finrank z.k (LinearMap.ker (B.map z.f).mulVecLin) = finrank z.k (Univ.sol z (Set.range fun i l => B i l)) := by
    refine ((LinearEquiv.ofEq _ _ ?_).trans (((Pi.basisFun A ι).constr z.k).ofSubmodule' _)).finrank_eq
    ext x
    refine funext_iff.trans (Iff.trans ?_ Set.forall_mem_range.symm)
    simp [Matrix.mulVec, dotProduct, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  rw [e, e]
  exact ((Univ.open_sol (I := ⊥) Module.Finite.fg_top (sup_top_eq _)).2 _).of_le bot_le le le_rfl

theorem sym_map {ρ : MatRep F.G ι k} {ρ' : MatRep F.G κ k} {Z β} (h : β ∈ ρ.H1 A S.set Z k) (L : (ι → k) →ₗ[k] κ → k)
    (e : ∀ g t, L (ρ g *ᵥ β t) = ρ' g *ᵥ L (β t)) : L.compLeft _ β ∈ ρ'.H1 A S.set Z k :=
  ⟨fun z z' m => by simp [h.zero z z' m], fun z m z' m' z'' m'' => by simp [← h.add z m z' m' z'' m''],
    fun g z z' => (congrArg L (h.equiv g z z')).trans (e g _), fun z m g hg => by simp [h.unr z m g hg],
    fun z m => (h.cont z m).map (L.restrictScalars A)⟩

variable [IsCNL A]

theorem selmerCorank_dual {ρ : MatRep F.G ι k} (h : ρ.IsRep A S.set) : FiniteDimensional k (ρ.H1 A S.set (S.set \ E.P) k) ∧
    FiniteDimensional k ((ρ.tate A).H1 A S.set (S.set \ (S.set \ E.P)) k) ∧
    selmerCorank A S ρ = finrank k ((ρ.tate A).H1 A S.set (S.set \ (S.set \ E.P)) k) := by
  obtain ⟨m, D, u, u', P, P'⟩ := h.exists_square (IsBalanced.xi F.le S.isLevel)
  refine ⟨(P.equiv k).finiteDimensional, (P'.equiv k).finiteDimensional, (P.equiv k).finrank_eq.symm.trans (.trans ?_ (P'.equiv k).finrank_eq)⟩
  have := D.mulVecLin.finrank_range_add_finrank_ker.trans Dᵀ.mulVecLin.finrank_range_add_finrank_ker.symm
  rw [← Matrix.rank, ← Matrix.rank, D.rank_transpose] at this
  exact Nat.add_left_cancel this

theorem selmerCorank_le_sum {M : MatRep F.G (Fin n) k} {ρ : Fin n → MatRep F.G Unit k} (h : ∀ a, (ρ a).IsRep A S.set)
    (tri : ∀ g a c, c < a → M g a c = 0) (e : ∀ a g, ρ a g () () = M g a a) : selmerCorank A S M ≤ ∑ a, selmerCorank A S (ρ a) := by
  by_cases fin : Module.Finite k (M.H1 A S.set (S.set \ E.P) k)
  swap; · exact (finrank_of_not_finite fin).trans_le (Nat.zero_le _)
  let L (a) : (Fin n → k) →ₗ[k] Unit → k := .pi fun _ => .proj a
  obtain ⟨U, zero, le⟩ := FamilyConstruction.triangular (fun a => (L a).compLeft _ ∘ₗ (M.H1 A S.set (S.set \ E.P) k).subtype) _ (fun a => (selmerCorank_dual (h a)).1)
    (fun a => n - a) .univ fun β a _ H => sym_map (ρ := M) (ρ' := ρ a) β.2 (L a) fun g t => funext fun _ => by
      change ∑ c, M g a c * β.1 t c = ∑ _c : Unit, ρ a g () () * β.1 t a
      rw [Fintype.sum_eq_single a, Fintype.sum_unique, e]
      exact fun c ne => mul_eq_zero.2 (ne.lt_or_gt.imp (tri g a c) fun lt => congrFun₂ (H c (Finset.mem_univ _) (by omega)) t ())
  obtain rfl : U = ⊥ := U.eq_bot_iff.2 fun β m => Subtype.ext (funext₂ fun t a => congrFun₂ (zero β m a (Finset.mem_univ _)) t ())
  rwa [finrank_bot, zero_add] at le

theorem selmerCorank_last_le (p0 : (p : k) = 0) {M : MatRep F.G (Fin (n + 1)) k} {ρ : MatRep F.G Unit k} (hM : M.IsRep A S.set) (h : ρ.IsRep A S.set)
    (tri : ∀ g a c, c < a → M g a c = 0) (e : ∀ g, ρ g () () = M g (.last n) (.last n)) : selmerCorank A S ρ ≤ selmerCorank A S M := by
  obtain ⟨-, fin, eq⟩ := selmerCorank_dual hM
  rw [eq, (selmerCorank_dual h).2.2]
  let L : (Unit → k) →ₗ[k] Fin (n + 1) → k := .single k (fun _ => k) (Fin.last n) ∘ₗ .proj ()
  refine LinearMap.finrank_le_finrank_of_injective (f := (L.compLeft _).restrict fun β m => sym_map m L fun g t => funext fun a => ?_)
    fun x y H => Subtype.ext (funext₂ fun t _ => ?_)
  · rw [MatRep.tate_eq_dual p0 F.mu, MatRep.tate_eq_dual p0 F.mu]
    obtain rfl | lt := a.le_last.eq_or_lt
    · simp [L, MatRep.dual, Matrix.mulVec, dotProduct, Pi.single_apply, ← e]
    · simp [L, MatRep.dual, lt.ne, tri _ _ _ lt]
  · have : L (x.1 t) (.last n) = L (y.1 t) (.last n) := congrArg (·.1 t (.last n)) H
    simpa [L] using this

theorem selmerCorank_extend {B : Type} [CommRing B] [IsCNL B] [Algebra B k] (φ : A →+* B) [IsLocalHom φ] (e : algebraMap A k = (algebraMap B k).comp φ)
    {ρ : MatRep F.G ι k} (h : ρ.IsRep A S.set) : ρ.IsRep B S.set ∧ selmerCorank B S ρ = selmerCorank A S ρ := by
  let := φ.toAlgebra
  have : IsLocalHom (algebraMap A B) := ‹_›
  have : IsScalarTower A B k := .of_algebraMap_eq' e
  have bal := IsBalanced.xi F.le S.isLevel
  obtain ⟨m, D, u, -, P, -⟩ := h.exists_square bal
  exact ⟨h.extend B, ((h.presents_H1_extend B S.isLevel.1 bal.stable P).equiv k).finrank_eq.symm.trans (P.equiv k).finrank_eq⟩

variable (S) in
noncomputable def uRep : MatRep F.G Unit S.Λ := .ofChar (C.universalChar ℤ_[p] F.G S.set)

theorem uRep_apply (g a c) : uRep S g a c = of ℤ_[p] (S.toCl g) := mul_one (of ℤ_[p] (S.toCl g))

variable (S A) in
def IsChar (ρ : MatRep F.G Unit k) (𝔭 : Ideal S.Λ) : Prop :=
  ∃ φ : S.Λ →+* A, IsLocalHom φ ∧ RingHom.ker ((algebraMap A k).comp φ) = 𝔭 ∧ ρ = (uRep S).map ((algebraMap A k).comp φ)

theorem pt_local [PComplete p A] (φ : Pt ℤ_[p] S.LevelClassGroup A) (h : ∀ c, (φ.chr c : A) - 1 ∈ maximalIdeal A) : IsLocalHom φ := by
  have p0 : (p : ResidueField A) = 0 := (residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p A)
  have e := Pt.ofChr_eq (η := 1) (y := φ.map (residue A)) ((φ.map (residue A)).comp (algebraMap _ _)) ⟨⊥, inferInstance, p0, by simp⟩
    (fun _ => rfl) fun c => Ideal.Quotient.eq.2 (h c)
  refine ⟨fun μ u => .of_map (aug ℤ_[p] S.LevelClassGroup) _ (not_not.1 fun m => (u.map (residue A)).ne_zero ((RingHom.congr_fun e μ).trans ?_))⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (PadicInt.maximalIdeal_eq_span_p.le m)
  rw [Pt.ofChr_one, hc, map_mul, map_natCast, p0, zero_mul]

local instance instIsCNLPadicInt_artinConjecture : IsCNL ℤ_[p] := {}

theorem isRep_uRep : (uRep S).IsRep S.Λ S.set := C.isRep_universalChar ℤ_[p] S.isLevel

theorem IsChar.spec {ρ : MatRep F.G Unit k} {𝔭} (h : IsChar S A ρ 𝔭) :
    ∃ y : Point S.Λ, y.ker = 𝔭 ∧ ρ.IsRep A S.set ∧ selmerCorank A S ρ = selmerCorank S.Λ S ((uRep S).base y.k) := by
  obtain ⟨φ, _, e, rfl⟩ := h
  let := ((algebraMap A k).comp φ).toAlgebra
  exact ⟨⟨(algebraMap A k).comp φ⟩, e, selmerCorank_extend φ rfl (isRep_uRep.base k)⟩

theorem IsChar.isRep {ρ : MatRep F.G Unit k} {𝔭} (h : IsChar S A ρ 𝔭) : ρ.IsRep A S.set := h.spec.choose_spec.2.1

theorem selmerCorank_mono {ρ : MatRep F.G ι A} (h : ρ.IsRep A S.set) {y z : Point A} (le : y.ker ≤ z.ker) :
    selmerCorank A S (ρ.base y.k) ≤ selmerCorank A S (ρ.base z.k) := by
  obtain ⟨m, D, u, -, P, -⟩ := h.exists_square (IsBalanced.xi F.le S.isLevel)
  exact ((P.base_symbol y.k).equiv y.k).finrank_eq.ge.trans ((null_mono D le).trans ((P.base_symbol z.k).equiv z.k).finrank_eq.le)

variable {z : Point (Y n b S)} {i l : Fin (n + 1)} {ℓ : MatRep F.G Unit z.k}

theorem IsChar.selmerCorank_eq {ρ : MatRep F.G Unit k} (h : IsChar S A ρ (z.characterRatioPrimes i l)) (h0 : I0 n b S ≤ z.ker) (rep : ℓ.IsRep (Y n b S) S.set)
    (e : ∀ g, ℓ g () () = z.pt.ratio i l g) : selmerCorank A S ρ = selmerCorank (Y n b S) S ℓ := by
  let f : Y0 n b S →+* z.k := Ideal.Quotient.lift _ z.f h0
  let := f.toAlgebra
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk (I0 n b S)) Ideal.Quotient.mk_surjective
  have pt := (isLocPt_universalPoint n b S).map (Ideal.Quotient.mk (I0 n b S))
  have one (i g) : (Y0.chars n b S i g).1 - 1 ∈ maximalIdeal _ := by
    have := pt.mem (.y g i i)
    rwa [show (b.o n _).coord (.y g i i) = (1 : Y0 n b S) from Matrix.one_apply_eq i] at this
  have has (i) : S.Has (Y0.chars n b S i) := S.has_of_adic (maximalIdeal _) pt.p_mem (one i)
    (fun m => by
      obtain ⟨N, -, -, H⟩ : IsCont (Y0 n b S) fun g => (Y0.chars n b S i g).1 := pt.cont_y i i
      filter_upwards [H m 1] with g k
      rw [map_one, ringJacobson_eq_maximalIdeal] at k
      exact (Ideal.mul_le_inf k).1)
    fun w hw g hg => Units.ext ((congrArg (·.y i i) (pt.unr g ⟨w, hw, hg⟩)).trans (Matrix.one_apply_eq i))
  have de (g) : (S.desc (Y0.chars n b S i / Y0.chars n b S l) (S.toCl g)).1 = Y0.chars n b S i g * Y0.chars n b S l g⁻¹ := by
    rw [S.desc_toCl fun g m => by rw [MonoidHom.div_apply, has i g m, has l g m, div_one], MonoidHom.div_apply, map_inv]; rfl
  have sm (c) : (S.desc (Y0.chars n b S i / Y0.chars n b S l) c).1 - 1 ∈ maximalIdeal _ := by
    rw [← S.toCl_out c, de, ← mul_one (1 : Y0 n b S)]
    exact Ideal.mul_sub_mul_mem _ (one _ _) (one _ _)
  have ch : (S.ev (Y0.chars n b S i / Y0.chars n b S l)).chr = _ := Pt.chr_ofChr _ ⟨maximalIdeal _, inferInstance, pt.p_mem, sm⟩
  have h' : IsChar S (Y0 n b S) ℓ (z.characterRatioPrimes i l) := by
    refine ⟨S.ev (Y0.chars n b S i / Y0.chars n b S l), pt_local _ (by rwa [ch]), ?_, ?_⟩
    · rw [← RingHom.comap_ker]; exact congrArg (Ideal.comap _) (Ideal.ker_quotient_lift z.f h0)
    · ext g
      rw [MatRep.map_apply, Matrix.map_apply, uRep_apply, RingHom.comp_apply, ← Pt.coe_chr, ch, de, map_mul]
      exact e g
  obtain ⟨y, hy, -, e⟩ := h.spec
  obtain ⟨y', hy', -, e'⟩ := h'.spec
  rw [← (selmerCorank_extend (Ideal.Quotient.mk (I0 n b S)) rfl rep).2, e, e']
  exact (selmerCorank_mono isRep_uRep (hy.le.trans hy'.ge)).antisymm (selmerCorank_mono isRep_uRep (hy'.le.trans hy.ge))

theorem selmerCorank_le_succ (h0 : I0 n b S ≤ z.ker) (hS : S.IsDeep) (lt : i < l) (e : ∀ g, ℓ g () () = z.pt.ratio i l g) {v} (hv : v ∈ S.primes)
    (d : Deep v) (only : ∀ w ∈ S.primes, Deep w → z.pt.χ i (frob w) = z.pt.χ l (frob w) → w = v) : selmerCorank (Y n b S) S ℓ ≤ z.corank i l + 1 := by
  have fin : FiniteDimensional z.k (z.arrows i l) := GaloisCoincidences.finite h0 (GaloisCoincidences.std F i l) i l
  have inZ {w} (hw : w ∈ S.primes) (d : Deep w) : w.place ∈ S.set \ E.P := ⟨S.mem_primes.1 hw, fun m => d.not_wild (E.P_subset m)⟩
  have vZ := inZ hv d
  have st (g : F.G) {u} (m : u ∈ S.set \ E.P) : g • u ∈ S.set \ E.P := (IsBalanced.xi F.le S.isLevel).stable g g.2 u m
  let a (u : Place p) : ℓ.H1 (Y n b S) S.set (S.set \ E.P) z.k →ₗ[z.k] z.k := ⟨⟨fun β => β.1 (v.place, u) (), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have sub (β) {u u'} (m : u ∈ S.set \ E.P) (m' : u' ∈ S.set \ E.P) : a u β + β.1 (u, u') () = a u' β := congrFun (β.2.add _ vZ u m u' m') ()
  have act (β) (g : F.G) {u} (m : u ∈ S.set \ E.P) : a (g • u) β = a (g • v.place) β + z.pt.ratio i l g * a u β := by
    rw [← sub β (st g vZ) (st g m), β.2.equiv, ← e]
    exact congrArg _ (GaloisCoincidences.lin_unit ℓ g _ ())
  have loc (β) {w : F.Prime} (m : w.place ∈ S.set \ E.P) {g} (hg : g ∈ Dec w) : a (g • v.place) β = (z.pt.ratio i l g - 1) * -a w.place β := by
    have := act β g m
    rw [show g • w.place = w.place from hg] at this
    linear_combination -this
  have side (w : F.Prime) : up w = decide (l < i) ↔ w.place ∉ E.P := by simp [up, lt.not_gt]
  let Φ := (LinearMap.pi fun g : F.G => a (g • v.place)).prod (.pi fun w : F.Prime => if Wild w ∧ up w = decide (l < i) then -a w.place else 0)
  have Φ1 (β g) : (Φ β).1 g = a (g • v.place) β := rfl
  have Φ2 (β w) : (Φ β).2 w = if Wild w ∧ up w = decide (l < i) then -a w.place β else 0 := DFunLike.ite_apply (-a w.place) 0 β
  have mem (β) : Φ β ∈ z.arrows i l := by
    have unr (g) (m : g ∈ inertiaOff F.G S.set) : (Φ β).1 g = 0 := congrFun (β.2.unr _ vZ g m) ()
    refine ⟨fun g g' => by rw [Φ1, mul_smul]; exact act β g (st g' vZ), (β.2.cont _ vZ).map (LinearMap.proj ()), unr, fun w d => ?_,
      fun w k g hg => by rw [Φ2, if_pos k]; exact loc β ⟨S.mem_primes.1 (k.1.mem S), (side w).1 k.2⟩ hg, fun w k => by rw [Φ2, if_neg k]⟩
    by_cases hw : w ∈ S.primes
    · rw [Φ1, Φ1, loc β (inZ hw d) (tau_mem d.not_wild), loc β (inZ hw d) (frob_mem w), ← mul_assoc]
      exact congrArg (· * _) ((cobd_mem_arrows h0 i l).2.2.2.1 w d)
    · rw [unr _ ⟨w.place, mt S.mem_primes.2 hw, d.marked.isTau.1.1⟩, GaloisCoincidences.slope_zero, zero_mul]
      ext; simp [Point.pt, (isLocPt_universalPoint n b S).η_zero w fun k => hw (S.mem_primes.2 k.2)]
  refine (LinearMap.finrank_le_finrank_of_injective (f := Φ.codRestrict _ mem) ((injective_iff_map_eq_zero _).2 fun β H => ?_)).trans le_tsub_add
  have H1 (g : F.G) : a (g • v.place) β = 0 := congrArg (·.1.1 g) H
  have H2 (w : F.Prime) (m : w.place ∈ S.set \ E.P) : a w.place β = 0 := by
    obtain k | k := hS _ m.1
    · have : (Φ β).2 w = 0 := congrArg (·.1.2 w) H
      rwa [Φ2, if_pos ⟨k, (side w).2 m.2⟩, neg_eq_zero] at this
    have := (loc β m (frob_mem w)).symm
    rw [H1, mul_eq_zero, neg_eq_zero, sub_eq_zero] at this
    refine this.elim (fun r => ?_) id
    rw [only w (S.mem_primes.2 m.1) k, ← H1 1, one_smul]
    rw [← one_mul (z.pt.χ l _), ← r, GPt.ratio, mul_assoc, ← (GaloisCoincidences.specialFibreEquations_pt h0).mul, inv_mul_cancel, (GaloisCoincidences.specialFibreEquations_pt h0).one, mul_one]
  have H3 {u} (m : u ∈ S.set \ E.P) : a u β = 0 := by
    obtain ⟨g, hg⟩ : ∃ g : F.G, g • u = (F.prime u).place := ⟨⟨_, F.mover_mem u⟩, F.mover_smul u⟩
    rw [← inv_smul_smul g u, act _ _ (st g m), H1, hg, H2 _ (hg ▸ st g m), mul_zero, add_zero]
  refine Subtype.ext (funext fun ⟨u, u'⟩ => (em _).elim (fun m => funext fun _ => ?_) (β.2.zero u u'))
  have := sub β m.1 m.2
  rwa [H3 m.1, H3 m.2, zero_add] at this

end ArtinAllFields.EisensteinContinuation₃.CollisionDescent
