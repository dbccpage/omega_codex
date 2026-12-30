import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.SelmerSummand
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingIdeals.LeadingForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.Vector
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.GreenKernel
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SufficientSets.SelmerBundles
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr.SelmerSummand
open Matrix Lines Function ArtinSoluble.R.Red ArtinSoluble.R.Setting ArtinSoluble.R.Moduli IsLocalRing
attribute [local instance] R.Moduli.isCompleteNoetherianLocal_iwasawa
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : R.SliceRing p D.d} {B : D.Layer} {Q : Finset D.Probe} {S : Set (Place p)} {w : Place p}
variable {k A : Type} [Field k] [Algebra (Iwasawa X.Λbar D.Γ) k] [CommRing A] [Algebra (Iwasawa X.Λbar D.Γ) A] (η : B.Gal →* A)

variable (X A) in
def Gauss : Prop := ∀ a : (Iwasawa X.Λbar D.Γ), a ≠ 0 → IsUnit (algebraMap _ A a)

theorem Gauss.map (u : Gauss X A) (C : Type) [CommRing C] [Algebra (Iwasawa X.Λbar D.Γ) C] [Algebra A C] [IsScalarTower (Iwasawa X.Λbar D.Γ) A C] : Gauss X C :=
  fun a h => IsScalarTower.algebraMap_apply (Iwasawa X.Λbar D.Γ) A C a ▸ (u a h).map _
theorem gauss (i : Injective (algebraMap (Iwasawa X.Λbar D.Γ) k)) : Gauss X k := fun _ h => ((i.ne h).trans_eq (RingHom.map_zero _)).isUnit
theorem Gauss.ker (u : Gauss X k) (a) (h : algebraMap (Iwasawa X.Λbar D.Γ) k a = 0) : a ∈ (⊥ : D.Pt X).asIdeal := by_contra fun n => (u a n).ne_zero h

variable (X A) in
def θΓ : D.W →* A := (algebraMap (Iwasawa X.Λbar D.Γ) A).toMonoidHom.comp ((Units.coeHom _).comp (D.θtw X D.Γ))

variable (X A) in
theorem tw₀ : IsTw (Iwasawa X.Λbar D.Γ) ((D.VΓ X).base A) (pPlaces p) (θΓ X A) := by
  have e : ∀ g, D.VΓ X g = Iwasawa.of X.Λbar (D.toΓ g) • D.V (D.θtw X D.Γ) g := fun _ => rfl
  refine ⟨(VΓ_isRep subset_rfl).base A, isLevel_pPlaces _, (·.notMem_pPlaces), fun g i j => ?_, fun g hg => ?_, fun q => ?_⟩
  · simp only [MatRep.map_apply, map_apply, e, Matrix.smul_apply, V_cK_eq_V_inv_neg, toT_cK_eq_inv, map_inv D.toΓ]
  · rw [MatRep.map_apply, e, D.map_N _ hg, V_N _ _ hg, MonoidHom.map_one, one_smul]
    exact (algebraMap _ A).mapMatrix.map_one
  · rw [MatRep.map_apply, VΓ_φ]; exact diagonal_map (RingHom.map_zero _)

variable (X) in
theorem tw (a : Adm B S) : IsTw (Iwasawa X.Λbar D.Γ) (Tr.rep X η) S (θΓ X A) :=
  (tw₀ X A).twist a.anti _ a.level.2 a.level a.good fun g ⟨w, n, m⟩ => by rw [show B.toGal g = 1 from (QuotientGroup.eq_one_iff g).2 (a.unram w n ⟨m, g.2⟩), map_one]

theorem Gauss.simple (u : Gauss X A) (q : D.Probe) (j) (h : j ≠ 0) : IsUnit (algebraMap (Iwasawa X.Λbar D.Γ) A ((D.θtw X D.Γ (D.ξ j q.φ)).1 - 1)) :=
  u _ (simple_iff.1 (simple_bot (X := X) q) j h)

theorem Gauss.lined (u : Gauss X A) (a : Adm B S) (s : B.Splits Q) : (Tr.rep X η).Lined (Iwasawa X.Λbar D.Γ) (D.side true) S (S \ (D.side true).P) (marksK Q) (baseFieldRows A Q) :=
  (tw X η a).linedK true s fun q _ j h => by have := u.simple q j h; rwa [RingHom.map_sub, RingHom.map_one] at this

theorem rep_apply (g i j) : Tr.rep X η g i j = η (B.toGal g) * algebraMap (Iwasawa X.Λbar D.Γ) A (D.VΓ X g i j) := rfl

theorem rep_U {g : D.GK} (m : g.1 ∈ B.U) : Tr.rep X η g = (D.VΓ X).base A g :=
  Matrix.ext fun _ _ => by rw [rep_apply, show B.toGal g = 1 from (QuotientGroup.eq_one_iff g).2 m, map_one, one_mul]; rfl

theorem rep_res : (Tr.rep X η).res (L := B.U.toSubgroup) B.le_K = ((D.VΓ X).base A).res (L := B.U.toSubgroup) B.le_K := MonoidHom.ext fun g => rep_U η g.2

theorem rep_base [Algebra A k] [IsScalarTower (Iwasawa X.Λbar D.Γ) A k] : (Tr.rep X η).base k = Tr.rep X ((algebraMap A k).toMonoidHom.comp η) :=
  MonoidHom.ext fun _ => Matrix.ext fun _ _ => ((algebraMap A k).map_mul ..).trans (congrArg _ (IsScalarTower.algebraMap_apply (Iwasawa X.Λbar D.Γ) A k _).symm)

theorem noInv (h : D.Good w) : D.NoInv (⊥ : D.Pt X) w := fun j => by
  obtain ⟨-, g, m, hg, ne⟩ := h
  refine ⟨_, _root_.pow_mem m _, PointWeights.pow_mem_K1 hg, fun k => ne ?_⟩
  rw [PointWeights.wt_eq j (_root_.pow_mem hg _), mem_ptKer_bot] at k
  have : D.toΓ (⟨g, hg⟩ ^ (2 * p)) = 1 := congrArg Prod.snd k
  rwa [map_pow, pow_eq_one_iff_left (NeZero.ne _)] at this

theorem Gauss.reg (u : Gauss X k) (η : B.Gal →* k) (h : D.NoInv (⊥ : D.Pt X) w) : localInv (Tr.rep X η).lin w = ⊥ ∧ localInv ((Tr.rep X η).tate (Iwasawa X.Λbar D.Γ)).lin w = ⊥ := by
  have n := near_VΓ _ u.ker
  have le (ρ : MatRep D.GK (ZMod p) k) : localInv ρ.lin w ≤ localInv (ρ.res (L := B.U.toSubgroup) B.le_K).lin w := fun _ h g e => h ⟨g, B.le_K g.2⟩ e
  constructor <;> refine eq_bot_mono (le _) ?_
  · rw [rep_res]; exact n.localInv_eq_bot h _
  · rw [← MatRep.tate_res, rep_res, MatRep.tate_res]; exact (n.tate _).localInv_eq_bot h _

theorem Gauss.inv (u : Gauss X k) [Algebra k A] [IsScalarTower (Iwasawa X.Λbar D.Γ) k A] (h : D.Good w) : localInv (Tr.rep X η).lin w = ⊥ := by
  refine bot_unique fun x m => funext fun i => (Module.forall_dual_apply_eq_zero_iff k _).1 fun θ => congrFun (?_ : θ ∘ x = 0) i
  refine ((near_VΓ _ u.ker).localInv_eq_bot (noInv h) (L := B.U) B.le_K).le fun g e => funext fun i => .trans ?_ (congrArg θ (congrFun (m ⟨g, B.le_K g.2⟩ e) i))
  rw [MatRep.lin_apply, MatRep.lin_apply, rep_U η g.2]
  refine .trans (Finset.sum_congr rfl fun j _ => (θ.map_smul _ _).symm.trans (congrArg θ ?_)) (map_sum ..).symm
  exact (Algebra.smul_def ..).trans (congrArg (· * _) (IsScalarTower.algebraMap_apply (Iwasawa X.Λbar D.Γ) k A _).symm)

scoped instance instIsLocalHomResidueFieldRingHomAlgebraMap [IsLocalRing A] : IsLocalHom (algebraMap A (ResidueField A)) := inferInstanceAs (IsLocalHom (residue A))

theorem Gauss.triv [IsLocalRing A] (u : Gauss X A) (r : (Tr.rep X η).IsRep (Iwasawa X.Λbar D.Γ) S) {Z : Set _} (g : ∀ w ∈ Z, D.Good w) (h) (m : h ∈ (Tr.rep X η).cocycles (Iwasawa X.Λbar D.Γ) S) :
    h ∈ trivialOn (Tr.rep X η).lin Z := fun w hw =>
  Rep.FittingLeadingForm.tame_trivial (k := ResidueField A) (E := A) residue_surjective r (g w hw).1 (by rw [rep_base]; exact (u.map _).reg _ (noInv (g w hw))) ⟨m.mul, m.cont, m.unr⟩

theorem detects {y : D.Pt X} (s : B.Sufficient y Q) {ρ σ : MatRep D.GK (ZMod p) k} (n : D.Near y ρ) (f : RowFixed ρ)
    (un : ∀ g ∈ ArtinSoluble.inertiaOff D.K.toSubgroup (pPlaces p), ρ g = 1) (d : B.Detects (Iwasawa X.Λbar D.Γ) ρ (pPlaces p) Q) (eq : ∀ g : D.GK, g.1 ∈ B.U → σ g = ρ g)
    (sc : ∀ g, ∃ c : kˣ, σ g = c.1 • ρ g) (t : ∀ h ∈ σ.cocycles (Iwasawa X.Λbar D.Γ) S, h ∈ trivialOn σ.lin (S \ pPlaces p)) : σ.Detects (Iwasawa X.Λbar D.Γ) S (marksK Q) (baseFieldRows k Q) := fun h m z => by
  have gal := ((tw₀ X k).above s.splits).gal
  have e : σ.res gal.le = ρ.res gal.le := MonoidHom.ext fun g => eq _ g.2
  have c := lower (K := B.U) (R.Moduli.res_mem σ gal.le m) (fun g m => (eq _ g.2).trans (un _ m)) fun w k => (t h m w k).imp fun _ h g => h ⟨g, gal.le g.2⟩
  refine ArtinSoluble.Bundle.mem_range_iff.1 (cobd_of_res σ gal ?_ m.mul ?_) <;> rw [e] at c ⊢
  · exact (injective_iff_map_eq_zero _).2 fun x z => n.eq_zero_of_fixed s.inU B.U fun g m => sub_eq_zero.1 (congrFun z ⟨g, m⟩)
  refine ArtinSoluble.Bundle.mem_range_iff.2 (d _ c fun ⟨q, g⟩ => ?_)
  have mφ := φ_mem s.splits _ q.2
  obtain ⟨c, hc⟩ := sc (B.lift g)⁻¹
  have := GreenShapiro.coord_conj σ m.mul (ℓ := Pi.single 0 1) (x := q.1.φK) (by ext j; simp [eq q.1.φK mφ, f q j, Pi.single_apply, eq_comm]) (B.lift g)
  replace this := this.trans (inK_frobenius q.1 ▸ z q)
  rw [hc, vecMul_smul, smul_dotProduct, smul_eq_mul, c.mul_right_eq_zero, single_one_vecMul] at this
  rw [inK_of_mem (show (B.marked q g).φ ∈ B.U.toSubgroup from gal.conj_mem _ (B.lift g).2 _ mφ)]
  exact this

theorem Gauss.point₀ (u : Gauss X k) (η : B.Gal →* k) (a : Adm B S) (s : B.Sufficient (⊥ : D.Pt X) Q) : (Tr.rep X η).IsBundlePoint (Iwasawa X.Λbar D.Γ) S (marksK Q) (baseFieldRows k Q) := by
  have reg (w) (m : w ∈ S) := u.reg η ((em _).elim (s.inU.noInv w) fun n => noInv (a.good w ⟨m, n⟩))
  have t := tw X η a
  have n := near_VΓ _ u.ker
  obtain ⟨r, hr, H⟩ := s.spread
  obtain ⟨d, d'⟩ := H k (u r hr)
  have e : (Tr.rep X η).tate (Iwasawa X.Λbar D.Γ) = (Tr.rep X η).dual := by
    rw [MatRep.tate_eq_dual]
    · rw [← map_natCast (algebraMap (Iwasawa X.Λbar D.Γ) k), CharP.cast_eq_zero, map_zero]
    · intro g hg
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.sub_mem_ker_iff, D.eps_K g hg, map_one]
  have T := (Rep.Point.TotReg.mk D.K_complex a.level t.rep reg).tate
  exact ⟨(reg · · |>.1), (reg · · |>.2), detects s n ((rowFixed_VΓ D X).map _) (tw₀ X k).rep.unr d (fun _ => rep_U η) (fun _ => ⟨_, rfl⟩) (u.triv η t.rep a.good),
    baseFieldRows k Q, fun q => by rw [inK_frobenius, t.map_φ, diagonal_mulVec_single]; simp,
    detects s n.dual ((rowFixed_dual D X).map (algebraMap (Iwasawa X.Λbar D.Γ) k)) (tw₀ X k).rep.dual.unr d' (fun g m => by rw [e]; exact congrArg transpose (rep_U η (g := g⁻¹) (inv_mem m)))
      (fun g => by rw [e]; exact ⟨η.toHomUnits (B.toGal g⁻¹), rfl⟩)
      fun h m w hw => Rep.FittingLeadingForm.tame_trivial (k := k) (E := k) surjective_id T.rep hw.2 (T.inv w hw.1) ⟨m.mul, m.cont, m.unr⟩⟩

theorem rows_map {C : Type} [CommRing C] (f : A →+* C) : (fun i => f ∘ baseFieldRows A Q i) = baseFieldRows C Q := by ext; simp [Pi.single_apply]

theorem Gauss.point [IsLocalRing A] (u : Gauss X A) (a : Adm B S) (s : B.Sufficient (⊥ : D.Pt X) Q) :
    ((Tr.rep X η).base (ResidueField A)).IsBundlePoint (Iwasawa X.Λbar D.Γ) S (marksK Q) fun i => algebraMap A (ResidueField A) ∘ baseFieldRows A Q i := by
  rw [rep_base, rows_map]; exact (u.map _).point₀ _ a s

theorem Gauss.res [IsLocalRing A] [Algebra k A] [IsScalarTower (Iwasawa X.Λbar D.Γ) k A] (u : Gauss X A) (a : Adm B S) (s : B.Splits Q) {h Z}
    (m : h ∈ (Tr.rep X η).cocycles (Iwasawa X.Λbar D.Γ) (S ∪ primes D.K (marksK Q))) (t : h ∈ trivialOn (Tr.rep X η).lin Z) (θ : A →ₗ[k] k) {v} (e : sf D.K (marksK Q) (baseFieldRows A Q) h = v) :
    θ ∘ Sum.elim (fun z => η z.2 * v (.inl z.1)) (fun z => η z.2 * v (.inr z.1)) ∈ B.selmerBundle X Q k Z := by
  have := ((tw₀ X k).above s).res_mem (A := (Iwasawa X.Λbar D.Γ)) (η := η.toHomUnits.comp B.toGal) (v := v) (Z' := Z ∪ S \ pPlaces p)
    (fun g m => (congrArg η.toHomUnits ((QuotientGroup.eq_one_iff g).2 m)).trans (map_one _)) (tw₀ X k).rep.unr Set.subset_union_left Set.subset_union_right (by
      rw [rows_map, show ((D.VΓ X).base k).base A = (D.VΓ X).base A from MonoidHom.ext fun _ => Matrix.ext fun _ _ => (IsScalarTower.algebraMap_apply (Iwasawa X.Λbar D.Γ) k A _).symm]
      exact ⟨h, ⟨m, fun w => Or.rec (t w) (u.triv η ((tw X η a).rep.mono Set.subset_union_left) a.good h m w)⟩, e⟩) θ
  simp only [MonoidHom.comp_apply, B.toGal_lift] at this
  rw [Sum.comp_elim]; exact this

end ArtinSoluble.L.LagrangianBundles.Tr.SelmerSummand
