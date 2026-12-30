import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.HeckeCentral
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.DimensionBound
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.CyclicSummand
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.ProjectorDescent
noncomputable section
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open CategoryTheory RankInduction₂ IsLocalRing
open ArtinAllFields.OperatorCalculus (RankAt)
variable {p : ℕ} [Fact p.Prime] {W R L : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] {D : Setting p} {n : ℕ} {S : D.K.Lev} {𝔣 : RankInduction₂.Frame W n S} {𝔫 : Num D.K}
  {Z : Set (𝔣.Ops 𝔫)} {J : Ideal (𝕋 (OO W) D.K n)} {z : L → 𝔣.polys Z} {φ : L → 𝒰 (OO W) D.K n} {𝔷 𝔭 : Ideal (𝒰 (OO W) D.K n)}
seal Num.cx Num.op Num.sharp Num.ordWild

def famOf {A : ℕ → Type} [∀ j, CommRing (A j)] (V : Tower n 𝔫.K A) (G : Subring (𝔫.Ops n S A)) : Fam (StageRingProduct A) G where
  cx x := (𝔫.cx S x ⊥).obj V
  op x T := (𝔫.op x ⊥ T.1).app V
  hom x := (InductionComplexes.opHom S 𝔫 x V).elim fun f h => ⟨f.comp G.subtype, funext fun T => congrFun h T.1⟩
  iso x φ := (InductionComplexes.point S 𝔫 x V φ _ rfl).imp fun _ h T => h T.1

variable (Z) in
def fam : Fam (StageRingProduct (TruncatedStageRing 𝔣.Λ)) (𝔣.polys Z) := famOf ((𝔫.sharp 𝔣.y.st).obj (𝔣.ord 𝔫)) _

theorem fam_fin (dp : S.IsDeep) {x : StageRingProduct (TruncatedStageRing 𝔣.Λ) →+* R} (ae : FactorsThroughGerm x) : (∀ i, ∃ r, RankAt (.id R) (𝟙 ((fam Z).cx x)) i r) ∧
    ∃ (k : ℕ) (r : ℤ →₀ ℕ), ∀ i, RankAt (.id R) ((p : R) ^ k • 𝟙 ((fam Z).cx x)) i (r i) := by
  obtain ⟨r, h⟩ := (Num.IsFin.ord (D := 𝔫)).betti (InductionComplexes.frame_datum_valid_of_isDeep 𝔣 dp) ae (.inl rfl)
  exact ⟨fun i => ⟨_, h.rankAt (by simp) i⟩, (Num.IsFin.ord (D := 𝔫)).perf_unif (InductionComplexes.frame_datum_valid_of_isDeep 𝔣 dp) ae (.inl rfl)⟩

theorem split_of_line {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra B R] [Module.Flat B R] {m j} {r : Fin m → B}
    (reg : RingTheory.Sequence.IsRegular B (List.ofFn r)) {Y : ArtinAllFields.OperatorCalculus.Cx R} {e e' : Y ⟶ Y}
    (h : ∃ (ι : kosLine (algebraMap B R ∘ r) j ⟶ Y) (π : _ ⟶ _), ArtinAllFields.OperatorCalculus.Htpy (ι ≫ π) (𝟙 _) ∧ ArtinAllFields.OperatorCalculus.Htpy (π ≫ ι) e) (eq : e = e') :
    Nonempty (Split j e' ((Ideal.span (.range r)).map (algebraMap B R))) := by
  obtain ⟨ι, π, a, b⟩ := h
  have perm : (List.ofFn r).Perm (Finset.univ.toList.reverse.map r) := List.ofFn_eq_map ▸ .map r
    ((List.perm_ext_iff_of_nodup (List.nodup_finRange _) (List.nodup_reverse.2 (Finset.nodup_toList _))).2 (by simp))
  convert split_of_kos (by simpa using (IsLocalRing.isRegular_of_perm reg perm).1.of_flat (S := R)) (ScalarKoszulComplex.kosLine_eq j _) a (eq ▸ b) using 2
  rw [Ideal.map_span]; congr 1; ext; simp

theorem Fam.mul {R₀ : Type} {E : Type*} [CommRing R₀] [Ring E] (𝓒 : Fam R₀ E) (x : R₀ →+* R) (V U) : 𝓒.op x (V * U) = 𝓒.op x U ≫ 𝓒.op x V :=
  (𝓒.hom x).elim fun f h => h ▸ f.map_mul V U

theorem Fam.descend_gen {R₀ H ι k : Type} {E : Type*} [CommRing R₀] [CommRing H] [Field k] [Fintype ι] [Ring E] (𝓒 : Fam R₀ E) (x : R₀ →+* R) {𝔮 : Ideal R} [𝔮.IsPrime]
    (ch : ∀ m : ℕ, (m : R) ∈ 𝔮 → m = 0) {h : R →+* H} (d : Den h 𝔮) (θ : E →+* H) (ξ : H →+* _) (hξ : ∀ a, ξ (h a) = RankInduction₂.gen 𝔮 a) (ρ : H →+* k)
    (ker : ∀ a, ρ (h a) = 0 ↔ a ∈ 𝔮) {j} (fin : ∃ r, RankAt (.id _) (𝟙 (𝓒.cx ((RankInduction₂.gen 𝔮).comp x))) j r) {T : ι → E}
    (v : ∃ (c : ι → k) (v : Vec (𝓒.cx ((ρ.comp h).comp x)) j), v.IsProj (∑ l, c l • 𝓒.op _ (T l)) ∧ ∀ U, v.val (𝓒.op _ U) = ρ (θ U)) :
    ∃ e ∈ Submodule.span (FractionRing (R ⧸ 𝔮)) (Set.range (𝓒.op ((RankInduction₂.gen 𝔮).comp x))), ∃ w : Vec _ j, w.IsProj e ∧ ∀ U, w.val (𝓒.op _ U) = ξ (θ U) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : _ →+* k, ∀ a, φ (RankInduction₂.gen 𝔮 a) = ρ (h a) := exists_frac (ρ.comp h) ker
  obtain ⟨c, v, pr, val⟩ := v
  have : CharZero (FractionRing (R ⧸ 𝔮)) := charZero_of_inj_zero fun m z => ch m (gen_zero.1 ((map_natCast ..).trans z))
  refine descend fin.choose_spec ((𝓒.hom _).elim fun f e => ⟨f.toMonoidHom, e⟩) (ξ.comp θ).toMonoidHom (𝓒.to φ fun a => hφ (x a)) pr fun U => (val U).trans (?_ : _ = φ (ξ (θ U)))
  obtain ⟨a, b, nb, e⟩ := d (θ U)
  refine mul_left_cancel₀ (mt (ker b).1 nb) ?_
  rw [← map_mul, e, ← hφ, ← hφ, ← hξ, ← hξ, ← e, map_mul, map_mul]

theorem Den.gen {H : Type} [CommRing H] {h : R →+* H} {𝔮 : Ideal R} [𝔮.IsPrime] (d : Den h 𝔮) (le : ∀ a, h a = 0 → a ∈ 𝔮) :
    ∃ ξ : H →+* _, (∀ a, ξ (h a) = RankInduction₂.gen 𝔮 a) ∧ ∃ P : Ideal H, P.IsPrime ∧ ∀ a, h a ∈ P ↔ a ∈ 𝔮 :=
  (d.field (RankInduction₂.gen 𝔮) (fun a z => gen_zero.2 (le a z)) fun _ => gen_zero.1).imp fun ξ e => ⟨e, _, RingHom.ker_isPrime ξ, fun a => by rw [RingHom.mem_ker, e, gen_zero]⟩

variable (𝔣 J 𝔭) in
structure Off : Prop where
  deep : S.IsDeep
  w : (uT (OO W) D.K n).w ∈ J
  height : ((J.comap 𝔣.ι).map (toRw 𝔣)).height ≤ Sh.codim (n + 1) S
  prime : 𝔭.IsPrime
  sol : sols _ n S ≤ 𝔭
  le : J ≤ RankInduction₂.hecke 𝔭
  char : ∀ m : ℕ, (m : 𝕋 (OO W) D.K n) ∈ RankInduction₂.hecke 𝔭 → m = 0
  interior : Purity₃.Interior S (RankInduction₂.hecke 𝔭)

variable (K : HeckeValueRing Z J) (s : Stalk 𝔣 (fun l => (z l).1) φ 𝔷) {P : Ideal K.H}

theorem x_apply (a) : 𝔣.x a = 𝔣.ι (Sh.lim 𝔣.Λ a) := by rw [RankInduction₂.Frame.x, RingHom.comp_apply]

theorem kills_frame (g : 𝕋 (OO W) D.K n →+* R) (j : FrameRingQuotient 𝔣 →+* R) (fl : j.Flat) (hj : ∀ a, j (toRw 𝔣 a) = g (𝔣.ι a)) {T : 𝔣.polys Z} {i}
    (k : Kills ((fam Z).op ((toRw 𝔣).comp (Sh.lim 𝔣.Λ)) T) i) : HomologicalComplex.homologyMap (𝔣.op (𝔣.ord 𝔫) g T.1) i = 0 := by
  exact (k.flat ((fam Z).to (x' := g.comp 𝔣.x) j fun a => by rw [RingHom.comp_apply, RingHom.comp_apply, hj, x_apply]) fl).homology

theorem HeckeValueRing.on_fam {g : 𝕋 (OO W) D.K n →+* R} (ξ : K.H →+* R) (hξ : ∀ a, ξ (K.h a) = g a)
    (h : ∃ e ∈ Submodule.span R (Set.range ((fam Z).op (g.comp 𝔣.x))), ∃ w : Vec _ (top (n + 1) 𝔫.K), w.IsProj e ∧ ∀ U, w.val ((fam Z).op _ U) = ξ (K.θ U)) :
    ∃ (e : 𝔣.Ops 𝔫 →₀ R) (val : _), (∀ T ∈ e.support, T ∈ 𝔣.polys Z) ∧ 𝔣.CutsOutRankOneEigenmodule (𝔣.ord 𝔫) g e val ∧ ∀ T ∈ 𝔣.polys Z, ∀ a b, 𝔣.Th J T a b → g b * val T = g a := by
  obtain ⟨e, m, v, pr, val⟩ := h
  exact K.on ξ hξ m pr val

def Stalk.word (l : s.e.support) : 𝔣.polys Z := (l.1.map z).prod

variable (P) in
def HeckeValueRing.Sees : Prop := ∃ (k : Type) (_ : Field k) (κ : s.B →+* k) (χ : K.H →+* k), P ≤ RingHom.ker χ ∧ (∀ a, κ (s.f (toRw 𝔣 a)) = χ (K.h (𝔣.ι a))) ∧
  ∑ l : s.e.support, κ (s.e l.1) * χ (K.θ (s.word l)) ≠ 0

theorem HeckeValueRing.sees (π : 𝒰 (OO W) D.K n →+* R) (G : K.H →+* R) (hG : ∀ a, G (K.h a) = π (data _ _ n a)) (y : Ideal R) [y.IsPrime] (e : y.comap π = 𝔷)
    (val : ∀ l, G (K.θ (z l)) - π (φ l) ∈ y) (le : P ≤ y.comap G) : K.Sees s P := by
  obtain ⟨k, _, q, hq⟩ := exists_field y
  obtain ⟨k', _, i, i', c⟩ := exists_common s.g (q.comp π) fun a => (hq _).trans (SetLike.ext_iff.1 (e.trans s.ker.symm) a)
  have (l : List L) : q (G (K.θ (l.map z).prod)) = q (π (l.map φ).prod) := by
    simp only [← hq, map_sub, sub_eq_zero] at val
    simp only [map_list_prod, List.map_map, Function.comp_def, val]
  refine ⟨k', _, i.comp s.κ, i'.comp (q.comp G), fun x m => by simpa [hq] using le m, fun a => by simp only [RingHom.comp_apply, s.comm, c, hG], ?_⟩
  have ne := (map_ne_zero i).2 s.val
  rw [Finsupp.sum, ← Finset.sum_coe_sort] at ne
  simpa only [map_sum, map_mul, RingHom.comp_apply, Stalk.word, this, c] using ne

variable {K s} [P.IsPrime] (h : K.Sees s P) (o : Off 𝔣 J 𝔭)
include h o

theorem HeckeValueRing.Sees.fills : letI := s.f.toAlgebra; ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsLocalRing Λ) (γ : s.B →+* Λ) (η : K.H →+* Λ) (Ω : Type) (_ : Field Ω) (ω : Λ →+* Ω)
    (𝔮 : Ideal (FrameRingQuotient 𝔣)), 𝔮.IsPrime ∧ (∀ a, toRw 𝔣 a ∈ 𝔮 ↔ 𝔣.ι a ∈ RankInduction₂.hecke 𝔭) ∧
    (Fills (fam Z) ((toRw 𝔣).comp (Sh.lim 𝔣.Λ)) (top (n + 1) 𝔫.K) 𝔮 (fun l : s.e.support => s.e l.1) s.word (.span (.range s.r)) (ω.comp γ) fun T => ω (η (K.θ T))) ∧
    Function.Injective ω ∧ (∀ a, γ (s.f (toRw 𝔣 a)) = η (K.h (𝔣.ι a))) ∧ ∀ x, IsUnit (η x) ↔ x ∉ P := by
  obtain ⟨k, _, κ, χ, le, comm, ne⟩ := h
  obtain ⟨j, hj⟩ := exists_rw 𝔣 K.h (K.ker.2 o.w)
  obtain ⟨𝔮, pr, h𝔮⟩ : ∃ 𝔮 : Ideal (FrameRingQuotient 𝔣), 𝔮.IsPrime ∧ ∀ a, toRw 𝔣 a ∈ 𝔮 ↔ 𝔣.ι a ∈ RankInduction₂.hecke 𝔭 := by
    obtain ⟨k, _, q, hq⟩ := @exists_field _ _ (RankInduction₂.hecke 𝔭) (o.prime.comap _)
    obtain ⟨j, hj⟩ := exists_rw 𝔣 q ((hq _).2 (o.le o.w))
    exact ⟨_, RingHom.ker_isPrime j, fun a => by rw [RingHom.mem_ker, hj, hq]⟩
  let := s.f.toAlgebra
  let := j.toAlgebra
  have : Module.Flat (FrameRingQuotient 𝔣) s.B := s.flat
  have su : Function.Surjective (toRw 𝔣) := toRw_surj
  obtain ⟨Λ, _, _, _, γ, η, e, inj, un, ht, val⟩ := exists_branch (R := FrameRingQuotient 𝔣) κ χ (su.forall.2 fun a => (comm a).trans (congrArg χ (hj a).symm)) le
  replace e (a) : γ (s.f (toRw 𝔣 a)) = η (K.h (𝔣.ι a)) := (e _).trans (congrArg η (hj a))
  obtain ⟨Ω, _, ω, hω⟩ := exists_field (⊥ : Ideal Λ)
  have iω : Function.Injective ω := (injective_iff_map_eq_zero' ω).2 hω
  refine ⟨Λ, _, ‹_›, γ, η, Ω, _, ω, 𝔮, pr, h𝔮, ⟨fun 𝔟 _ l => ?_, s.prime, fun a m => ?_, ?_, ?_, ?_⟩, iω, e, un⟩
  · have u (a) (n : 𝔣.ι a ∉ RankInduction₂.hecke 𝔭) : IsUnit (algebraMap _ (Localization.AtPrime 𝔟) (s.f (toRw 𝔣 a))) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔟 _).2 fun m => n ((h𝔮 a).1 (l m))
    have up := u p
    simp only [map_natCast] at up
    refine split_of_line s.reg (s.part 𝔭 o.prime o.sol o.interior _ _ (up (mt (o.char p) (NeZero.ne p))) u _ rfl) ((Finset.sum_coe_sort _ _).symm.trans (Finset.sum_congr rfl fun l _ => ?_))
    have : (l.1.map fun l => (z l).1).prod = (s.word l).1 := by rw [Stalk.word, SubmonoidClass.coe_list_prod, List.map_map]; rfl
    dsimp only; rw [this]; rfl
  · obtain ⟨a, rfl⟩ := su a
    exact (h𝔮 a).2 (o.le (K.ker.1 ((map_eq_zero_iff η inj).1 ((e a).symm.trans ((hω _).1 m)))))
  · rw [RingHom.ker_comp_of_injective _ iω]
    have := s.prime
    refine (ht.trans (o.height.trans' (Ideal.height_mono fun a m => ?_))).trans ?_
    · obtain ⟨a, rfl⟩ := su a
      exact Ideal.mem_map_of_mem _ (K.ker.1 ((hj a).symm.trans m))
    · simpa using length_le_height s.reg.1 (𝔭 := .span (.range s.r)) fun r m => Ideal.subset_span (List.mem_ofFn.1 m)
  · obtain ⟨g, hg, v⟩ := K.eig (ω.comp η) (iω.comp inj)
    exact ⟨g.comp 𝔣.x, fun a => (congrArg ω (e _)).trans (hg _).symm, v⟩
  · simpa only [map_sum, map_mul, RingHom.comp_apply] using ((val _ _ _ ne).map ω).ne_zero

theorem HeckeValueRing.Sees.alone : ∃ V a, K.θ V ∉ P ∧ 𝔣.x a ∉ RankInduction₂.hecke 𝔭 ∧ ∀ i U, i ≠ top (n + 1) 𝔫.K ∨ K.θ U = 0 →
    Kills ((fam Z).op ((toRw 𝔣).comp (Sh.lim 𝔣.Λ)) (scalar Z a * V * U)) i := by
  obtain ⟨Λ, _, _, γ, η, Ω, _, ω, 𝔮, pr, h𝔮, F, -⟩ := h.fills o
  obtain ⟨k, _, κ, χ, le, comm, ne⟩ := h
  let := s.f.toAlgebra
  have : Module.Flat (FrameRingQuotient 𝔣) s.B := s.flat
  obtain ⟨fin, m, r, far⟩ := fam_fin (Z := Z) o.deep (ae_frame (toRw 𝔣))
  have sc (a) : (fam Z).op ((toRw 𝔣).comp (Sh.lim 𝔣.Λ)) (scalar Z a) = toRw 𝔣 (Sh.lim _ a) • 𝟙 _ := op_scalar ..
  obtain ⟨V, nV, u, nu, kl⟩ := F.alone (κ := κ) fin (χ.comp K.θ) ne (fun a => by
    obtain ⟨a, rfl⟩ := rw_surj a
    exact ⟨_, sc a, (congrArg χ (K.θ_scalar a)).trans (comm _).symm⟩) r.support
  obtain ⟨a, e⟩ := rw_surj ((p : FrameRingQuotient 𝔣) ^ m * u)
  have np := h𝔮 p
  simp only [map_natCast] at np
  refine ⟨V, a, fun m => nV (le m), fun k => ?_, fun i U z => ?_⟩
  · exact NeZero.ne p (o.char p (np.1 (pr.mem_of_pow_mem m ((pr.mem_or_mem (e ▸ (h𝔮 (Sh.lim _ a)).2 k)).resolve_right nu))))
  · rw [Fam.mul, Fam.mul, sc, e]
    exact kills_far (far i) fun m => kl i m U (z.imp_right fun z => by simp only [z, map_zero])

theorem HeckeValueRing.Sees.ordPure (d : Den K.h (RankInduction₂.hecke 𝔭)) (hP : ∀ a, K.h a ∈ P ↔ a ∈ RankInduction₂.hecke 𝔭) : 𝔣.OrdPure Z J (RankInduction₂.hecke 𝔭) := by
  have : (RankInduction₂.hecke 𝔭).IsPrime := o.prime.comap _
  constructor
  · obtain ⟨Λ, _, _, γ, η, Ω, _, ω, 𝔮, pr, h𝔮, F, inj, e, un⟩ := h.fills o
    obtain ⟨ξ, hξ, -⟩ := d.gen fun _ z => o.le (K.ker.1 z)
    let := s.f.toAlgebra
    exact K.on_fam ξ hξ <| (fam Z).descend_gen 𝔣.x o.char d K.θ ξ hξ ((residue Λ).comp η) (by simp [un, hP])
      ((fam_fin o.deep (InductionComplexes.frame_ae 𝔣 _)).1 _) (F.vec inj γ (fun T => η (K.θ T)) (fun _ => rfl) (fun _ => rfl) (fun a n => by
        obtain ⟨a, rfl⟩ := rw_surj a
        rwa [RingHom.algebraMap_toAlgebra, e, un, hP, ← h𝔮]) (residue Λ) _ fun a => by
          rw [RingHom.algebraMap_toAlgebra]; repeat rw [RingHom.comp_apply]
          rw [x_apply, e])
  · obtain ⟨V, a, nV, na, k⟩ := h.alone o
    have nT : K.θ (scalar Z a * V) ∉ P := by rw [K.θ.map_mul, K.θ_scalar]; exact P.primeCompl.mul_mem (mt (hP _).1 na) nV
    generalize scalar Z a * V = T at k nT
    obtain ⟨a, b, nb, e⟩ := d (K.θ T)
    obtain ⟨j, fl, hj⟩ := exists_flat 𝔣
    refine ⟨T.1, T.2, ⟨a, by rw [← hP, ← e]; exact P.primeCompl.mul_mem (mt (hP _).1 nb) nT, b, nb, K.th.2 e⟩, fun U m i z => ?_⟩
    have := k i (⟨U, m⟩ * T) (z.imp_right fun z => by rw [K.θ.map_mul, K.inj (((K.ω_θ ⟨U, m⟩).trans z).trans K.ω.map_zero.symm), zero_mul])
    rw [← mul_assoc] at this
    have := kills_frame _ j fl hj this
    rwa [Subring.coe_mul, Subring.coe_mul] at this

end ArtinAllFields.EF.Sh.AutomorphicLocus
