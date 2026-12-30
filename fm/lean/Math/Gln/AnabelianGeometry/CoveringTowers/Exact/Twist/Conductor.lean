import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Model
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Defs
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Magnus
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Nakayama
import Gln.AnabelianGeometry.CoveringTowers.First.Main

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist.Magnus

open Function MonoidAlgebra Submodule

section GroupRing

variable {Q R R' Δ : Type} [Group Q] [CommRing R] [CommRing R'] [Group Δ]

def diagonal (χ : Q →* R) (d : Q →* Δ) : Q →* R[Δ] := singleHom.comp (χ.prod d)

@[simp]
theorem diagonal_apply (χ : Q →* R) (d : Q →* Δ) (x : Q) : diagonal χ d x = single (d x) (χ x) := rfl

variable [TopologicalSpace R] [TopologicalSpace R']

abbrev groupRingTopology : TopologicalSpace R[Δ] := moduleTopology R R[Δ]

attribute [local instance] groupRingTopology

variable [IsTopologicalRing R] [IsTopologicalRing R'] [Finite Δ]

theorem isTopologicalRing_groupRing : IsTopologicalRing R[Δ] := IsModuleTopology.isTopologicalRing R _

attribute [local instance] isTopologicalRing_groupRing

def coeffHomeomorph : R[Δ] ≃ₜ (Δ → R) :=
  ⟨(basis Δ R).equivFun.toEquiv, IsModuleTopology.continuous_of_linearMap (basis Δ R).equivFun.toLinearMap,
    IsModuleTopology.continuous_of_linearMap (basis Δ R).equivFun.symm.toLinearMap⟩

theorem t2Space_groupRing [T2Space R] : T2Space R[Δ] := coeffHomeomorph.symm.t2Space

omit [IsTopologicalRing R] in
theorem continuous_mapRingHom {φ : R →+* R'} (hφ : Continuous φ) : Continuous (mapRingHom Δ φ) :=
  IsModuleTopology.continuous_of_ringHom (R := R) _ <| by
    rw [mapRingHom_comp_algebraMap]
    exact (continuous_algebraMap R' _).comp hφ

theorem exists_ringHom (p : ℕ) [Fact p.Prime] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
    [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R] [CompactSpace R] [TotallyDisconnectedSpace R] {χ : Q →* R}
    (hχ : Continuous χ) {d : Q →* Δ} (hd : IsOpen (d.ker : Set Q)) :
    ∃ Ψ : Iwasawa p Q →+* R[Δ], Continuous Ψ ∧ ∀ x, Ψ (Iwasawa.of p x) = diagonal χ d x := by
  have : CompactSpace R[Δ] := coeffHomeomorph.symm.compactSpace
  have : TotallyDisconnectedSpace R[Δ] := coeffHomeomorph.symm.totallyDisconnectedSpace
  have : ContinuousSMul ℤ_[p] R[Δ] := IsScalarTower.continuousSMul R
  have h : Continuous ((of R Δ).comp d) := continuous_of_continuousAt_one _ <|
    Filter.EventuallyEq.continuousAt (y := of R Δ 1) <|
      Filter.mem_of_superset (hd.mem_nhds (one_mem _)) fun x hx => congrArg (of R Δ) hx
  let f : Q →ₜ* R[Δ] := ⟨diagonal χ d, (hχ.smul h).congr fun x => by simp⟩
  exact ⟨Iwasawa.lift p f, Iwasawa.continuous_lift f, Iwasawa.lift_of f⟩

end GroupRing

attribute [local instance] groupRingTopology isTopologicalRing_groupRing t2Space_groupRing

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G} {C : Subgroup Φ.group} {κ Δ : Type} [Fintype κ] [DecidableEq κ] [Finite Δ]

local notation "Λ" => Iwasawa p (Layer (Extension.kernel Φ))

variable (Φ) in
def universalCharacter : Φ.kernel →* Λ := (Iwasawa.of p).comp (Layer.mk Φ.kernel).toMonoidHom

@[simp]
theorem universalCharacter_apply (x : Φ.kernel) : universalCharacter Φ x = Iwasawa.of p (Layer.mk _ x) := rfl

omit [Fact p.Prime] in
theorem continuous_conj (c : Φ.group) : Continuous (MulAut.conjNormal c : MulAut Φ.kernel) :=
  Continuous.subtype_mk (by fun_prop : Continuous fun x : Φ.kernel => c * x * c⁻¹) _

open First in
theorem exists_smul_mem_powerSpan (h : Setting ρ Φ) (M : Model Φ) [C.Normal]
    (hC : (C : Set Φ.group) ∈ large p Φ.group) (j : ℕ) {q : Ideal Λ} [q.IsPrime] (hp : (p : Λ) ∈ q)
    (hq : ¬ q.IsMaximal) : ∃ u ∉ q, ∀ f : Module.End Λ M.complex.module,
      u ^ p ^ j • f ∈ powerSpan Λ p (p ^ j) (linearMaps M.action C) := by
  obtain ⟨hg, _, hρ⟩ := h
  have := M.rank_eq
  obtain ⟨b, hb⟩ : ∃ b : Layer Φ.kernel ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p]), ∀ e x,
      (b (layerAction Φ e x)).toAdd = ((ρ.comap Φ.proj Φ.proj_surjective).hom e).mulVec (b x).toAdd :=
    exists_layerEquiv hρ
  obtain ⟨F⟩ : Nonempty (M.complex.Fibre (genericPoint p _ (FractionRing (Reduced p (Layer Φ.kernel))))) := by
    refine M.complex.nonempty_fibre ⟨_, M.complex.param_mem ⟨0, by omega⟩, Ne.isUnit fun h => ?_⟩
    refine M.complex.isBasis.notMem_span_insert_image M.complex.span_param (Set.notMem_empty ⟨0, by omega⟩) ?_
    exact Ideal.mem_of_dvd _ (genericPoint_eq_zero.1 h) (Ideal.subset_span (Set.mem_insert _ _))
  exact exists_conductor_notMem F hb (fun e => (exists_conj M.action C e).imp fun _ => And.right)
    (closure_linearMaps_eq_top M.action C hb (by omega) F
      (span_linearMaps_eq_top M.action hb hg (by omega) hC (fun _ => genericPoint_eq_zero.1) F) j) hp hq

section Commutative

variable {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B] {ψ : Φ.kernel →* B}

theorem IsCrossedHom.exists_linearMap {f : Φ.kernel → B} (hf : IsCrossedHom ψ f) (M : Model Φ) {δ : Λ →+* B}
    (hδ : Continuous δ) (hψ : ∀ x, δ (Iwasawa.of p (Layer.mk _ x)) = ψ x) :
    ∃ L : M.complex.module →ₛₗ[δ] B, ∀ x, L (M.hom x).toAdd = f (Subgroup.inclusion (derived_kernel_le Φ 1) x) := by
  let i := Subgroup.inclusion (derived_kernel_le Φ 1)
  have : T2Space (Multiplicative M.complex.module) := inferInstanceAs (T2Space M.complex.module)
  have : T1Space (Multiplicative B) := inferInstanceAs (T1Space B)
  have hi (x) : ψ (i x) = 1 := by rw [← hψ, Layer.mk_eq_one_iff.2 x.2, _root_.map_one, _root_.map_one]
  let f' : derived Φ.kernel 1 →ₜ* Multiplicative B :=
    ⟨.mk' (fun x => .ofAdd (f (i x))) (by simp [hf.map_mul, hi, -Subtype.forall]),
      continuous_ofAdd.comp (hf.continuous.comp (continuous_inclusion (derived_kernel_le Φ 1)))⟩
  obtain ⟨m, hm⟩ : ∃ m : _ →ₜ* _, ∀ x, m (M.hom x) = f' x :=
    ⟨_, Profinite.descend_apply _ M.surjective f' fun x hx => Layer.apply_eq_one f' ((M.hom_eq_one x).1 hx)⟩
  obtain ⟨L, hc, hL⟩ : ∃ L : M.complex.module →+ B, Continuous L ∧ ∀ x, L (M.hom x).toAdd = f (i x) :=
    ⟨AddMonoidHom.toMultiplicative.symm m.toMonoidHom, m.continuous, hm⟩
  refine ⟨⟨L.toAddHom, fun a v => (?_ : L (a • v) = δ a * L v)⟩, hL⟩
  induction a using Iwasawa.induction_on with
  | closed => exact isClosed_eq (hc.comp (continuous_id.smul continuous_const)) (hδ.mul_const _)
  | add a b ha hb => rw [add_smul, map_add, map_add, ha, hb, add_mul]
  | of t =>
    obtain ⟨z, rfl⟩ := Layer.mk_surjective _ t
    obtain ⟨x, rfl⟩ := M.exists_hom_eq v
    have e : i (MulAut.conjNormal z.1 x) = z * i x * z⁻¹ := rfl
    rw [← M.inner, ← M.hom_conj, hL, hL, e, hf.map_conj, ← e, hi, hψ]
    simp

omit [Fintype κ] in
theorem Frame.exists_linearMap [Algebra Λ B] {s : Λ} (F : Frame κ ψ s) (M : Model Φ) {δ : Λ →+* B}
    (hδ : Continuous δ) (hψ : ∀ x, δ (Iwasawa.of p (Layer.mk _ x)) = ψ x) (ε : B →ₐ[Λ] Λ) (hε : ∀ a, ε (δ a) = a) :
    ∃ μ : Module.End Λ M.complex.module →ₛₗ[δ] Matrix κ κ B,
      (∀ f c, (∀ v, f v = M.action.rep c v) → μ f = F.matrix (MulAut.conjNormal c)) ∧
        ∀ i j, ∃ f, μ f = .single i j (δ (s ^ 2) * algebraMap Λ B (s ^ 2)) := by
  choose L hL using fun m => (F.isCrossedHom m).exists_linearMap M hδ hψ
  let v l := M.bracket (F.pivot ^ F.exponent) (F.other l)
  have hv (l m) : L m (v l) = _ := (hL m _).trans (F.cocycle_cycle l m)
  refine ⟨⟨⟨fun f => .of fun l m => L m (f (v l)), fun _ _ => Matrix.ext fun _ _ => map_add (L _) _ _⟩,
    fun a _ => Matrix.ext fun _ _ => (L _).map_smulₛₗ a _⟩, fun f c hf => Matrix.ext fun l m => ?_, fun i j => ?_⟩
  · exact (congrArg (L m) ((hf _).trans (M.hom_conj c _).symm)).trans (hL m _)
  refine ⟨LinearMap.smulRight (S := Λ) ⟨⟨fun w => ε (L i w), by simp⟩, by simp [hε]⟩ (v j), Matrix.ext fun l m => ?_⟩
  change L m (ε (L i (v l)) • v j) = _
  rw [LinearMap.map_smulₛₗ, hv, hv]
  by_cases hl : i = l <;> simp [Matrix.single_apply, hl, eq_comm (a := l)]

end Commutative

theorem Frame.span_eq_top (h : Setting ρ Φ) [C.Normal] (hC : (C : Set Φ.group) ∈ large p Φ.group) [CommGroup Δ]
    (hΔ : IsPGroup p Δ) {d : Φ.kernel →* Δ} (hd : IsOpen (d.ker : Set Φ.kernel)) (hd' : Surjective d) {s : Λ}
    (F : Frame κ (diagonal (universalCharacter Φ) d) s) {k : Type} [Field k] [CharP k p] (φ : Λ →+* k)
    (hs : φ s ≠ 0) :
    span k (Set.range fun c : C => (F.matrix (MulAut.conjNormal c.1)).map (mapRingHom Δ φ)) = ⊤ := by
  obtain ⟨M⟩ := nonempty_model Φ h.genus
  obtain ⟨d', hopen, rfl⟩ := Layer.exists_character d hd
  obtain ⟨δ, hδ, hψ⟩ := exists_ringHom p (Iwasawa.continuous_of (p := p)) hopen
  let ε := lift Λ Λ Δ 1
  have hε (a) : ε (δ a) = a := DFunLike.congr_fun (Iwasawa.hom_ext (f := ε.toRingHom.comp δ) (g := .id _)
    ((IsModuleTopology.continuous_of_linearMap ε.toLinearMap).comp hδ) continuous_id (by simp [hψ, ε])) a
  obtain ⟨μ, hμ, hunit⟩ := F.exists_linearMap M hδ (fun _ => hψ _) ε hε
  obtain ⟨t, ht⟩ : ∃ t, δ (Iwasawa.of p t) = algebraMap Λ _ (s + 1) := ⟨_, (hψ _).trans F.map_pow⟩
  have hts : Iwasawa.of p t = s + 1 := (hε _).symm.trans (ht ▸ ε.commutes _)
  have hδs : δ s = algebraMap Λ _ s := by rwa [hts, map_add, map_add, map_one, map_one, add_left_inj] at ht
  obtain ⟨j, hj⟩ := hΔ.exists_card_eq
  have : CharP k[Δ] p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have hpow (b : Λ[Δ]) : mapRingHom Δ φ b ^ p ^ j = algebraMap k _ (φ (ε b)) ^ p ^ j := by
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, add_pow_char_pow, ha, hb]
    | single x a => simp [ε, ← hj]
  have := RingHom.ker_isPrime φ
  obtain ⟨u, hu, hspan⟩ := exists_smul_mem_powerSpan h M hC j (q := RingHom.ker φ) (by simp) fun hm =>
    hs <| (IsLocalRing.eq_maximalIdeal hm).ge fun hs => by
      simpa [eq_sub_of_add_eq hts.symm] using hs.map (Iwasawa.augmentation p _)
  let ν := (mapRingHom Δ φ).mapMatrix.toAddMonoidHom.comp μ.toAddMonoidHom
  have hν (a : Λ) (f) : ν (a • f) = mapRingHom Δ φ (δ a) • ν f := Matrix.ext fun l m => by simp [ν]
  have hν' (a : Λ) (f) : ν (a ^ p ^ j • f) = φ a ^ p ^ j • ν f := by
    rw [hν, _root_.map_pow, _root_.map_pow, hpow, hε, ← _root_.map_pow, algebraMap_smul]
  set S := span k (Set.range fun c : C => (F.matrix (MulAut.conjNormal c.1)).map (mapRingHom Δ φ))
  have hS (f) : ν f ∈ S := by
    obtain ⟨f', hf⟩ := hspan f
    have : ν (u ^ p ^ j • f + p • f') ∈ S := by
      refine (AddSubgroup.closure_le (S.toAddSubgroup.comap ν)).2 ?_ hf
      rintro _ ⟨a, f, ⟨c, hc, hf⟩, rfl⟩
      change ν _ ∈ S
      rw [hν']
      exact S.smul_mem _ (subset_span ⟨⟨c, hc⟩, congrArg (Matrix.map · _) (hμ f c hf).symm⟩)
    rwa [map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul, add_zero, hν',
      S.smul_mem_iff (pow_ne_zero _ hu)] at this
  refine (eq_top_iff_forall_basis_mem ((basis Δ k).matrix κ κ)).2 fun ⟨l, m, y⟩ => ?_
  obtain ⟨x, rfl⟩ := hd' y
  obtain ⟨f, hf⟩ := hunit l m
  refine (S.smul_mem_iff (mul_ne_zero ((Group.isUnit x).map (universalCharacter Φ) |>.map φ).ne_zero
    (pow_ne_zero (2 + 2) hs))).1 ?_
  convert hS (universalCharacter Φ x • f)
  rw [hν, pow_add]
  simp [ν, hf, hψ, hδs]

theorem Frame.exists_conductor (h : Setting ρ Φ) [C.Normal] (hC : (C : Set Φ.group) ∈ large p Φ.group) [Group Δ]
    (hΔ : IsPGroup p Δ) {d : Φ.kernel →* Δ} (hd : IsOpen (d.ker : Set Φ.kernel)) (hd' : Surjective d)
    (hle : C ≤ fixer (Layer.mk Φ.kernel) ⊓ fixer d) {s : Λ} (F : Frame κ (diagonal (universalCharacter Φ) d) s) :
    ∃ (n : ℕ) (b : Λ), ∀ X,
      (s ^ n + b * p) • X ∈ span Λ (Set.range fun c : C => F.matrix (MulAut.conjNormal c.1)) := by
  obtain rfl | hs := eq_or_ne s 0
  · exact ⟨1, 0, by simp⟩
  have hfix (c : C) : c.1 ∈ fixer (diagonal (universalCharacter Φ) d) := fun x =>
    congr(single $((hle c.2).2 x) (Iwasawa.of p $((hle c.2).1 x)))
  have hab : Surjective (Abelianization.of (G := Δ)) := QuotientGroup.mk_surjective
  refine Nakayama.exists_conductor hΔ (fun c c' => ⟨s ^ 2, c' * c, ?_⟩) fun k _ _ φ hφ => ?_
  · rw [F.matrix_mul (.of_ne_zero hs) (continuous_conj _) (hfix c') (hfix c), ← map_mul]
    rfl
  let a := mapDomainAlgHom Λ Λ (Abelianization.of (G := Δ))
  exact Frame.span_eq_top h hC (hΔ.of_surjective _ hab) (d := Abelianization.of.comp d)
    (Subgroup.isOpen_mono (fun x (hx : d x = 1) => by simp [hx]) hd) (hab.comp hd')
    (F.map a.toRingHom (IsModuleTopology.continuous_of_linearMap a.toLinearMap) (fun x => by simp [a]) (a.commutes s)) φ hφ

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist.Magnus
