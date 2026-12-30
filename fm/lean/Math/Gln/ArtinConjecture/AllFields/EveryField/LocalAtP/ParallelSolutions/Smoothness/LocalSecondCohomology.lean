import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.HomomorphismLifting
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.JacobianCriterion
import Gln.ArtinConjecture.AllFields.GaloisPoints.DemushkinPresentation
noncomputable section
namespace ArtinAllFields.EF.LocTwo
open ArtinSoluble ArtinSoluble.CA DiscreteCohomology Dual Function Gal Filter IsLocalRing
open LocalPair (Killed LG)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {v : F.Prime} {A M N : Type} [CommRing A] [IsCNL A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] {χ χ' : Dec v →* A} {c : Dec v → Dec v → M} {u : Dec v → M} {k : A}

variable (χ) in
structure Chr : Prop where
  cont : IsCont A χ
  small : ∀ g, χ g - 1 ∈ maximalIdeal A

variable (χ c) in
structure Two : Prop where
  cont : IsCont A fun x : Dec v × Dec v => c x.1 x.2
  rel : ∀ a b d, c (a * b) d + c a b = χ a • c b d + c a (b * d)

variable (χ c u k) in
structure Bounds : Prop where
  cont : IsCont A u
  rel : ∀ a b, k • c a b = χ a • u b - u (a * b) + u a

theorem Two.map (h : Two χ c) (f : M →ₗ[A] N) : Two χ fun a b => f (c a b) := ⟨h.1.map f, fun a b d => by simpa only [map_add, map_smul] using congrArg f (h.2 a b d)⟩
theorem Bounds.map (h : Bounds χ c u k) (f : M →ₗ[A] N) : Bounds χ (fun a b => f (c a b)) (fun a => f (u a)) k :=
  ⟨h.1.map f, fun a b => by simpa only [map_add, map_sub, map_smul] using congrArg f (h.2 a b)⟩

theorem uniform (h : IsLocallyConstant fun x : Dec v × Dec v => c x.1 x.2) :
    ∃ U : OpenNormalSubgroup (𝔾 p), ∀ u : Dec v, u.1.1 ∈ U → ∀ a b, c (a * u) b = c a b := by
  have : CompactSpace (LG F.K v.place) := isCompact_iff_compactSpace.1 (v.place.isClosed_D.inter F.K.isClosed).isCompact
  let i (g : LG F.K v.place) : Dec v := ⟨⟨g, g.2.2⟩, g.2.1⟩
  have ci : Continuous i := (continuous_subtype_val.subtype_mk _).subtype_mk _
  exact (Selmer.uniform_right (h.comp_continuous (ci.prodMap ci))).imp fun U e u m a b => e ⟨u.1, u.2, u.1.2⟩ m ⟨a.1, a.2, a.1.2⟩ ⟨b.1, b.2, b.1.2⟩

variable (v) in
theorem exists_field (U : OpenNormalSubgroup (𝔾 p)) : ∃ (L : LimitField p) (i : Dec v →* L.toSubgroup) (r : L.toSubgroup → Dec v), (∀ g, (i g).1 = g.1.1) ∧
    (∀ g, r (i g) = g) ∧ (∀ x : L.toSubgroup, ↑x ∈ v.place.D → ∃ g, i g = x) ∧ ∀ x, QuotientGroup.mk (s := U.toSubgroup) (r x).1.1 = QuotientGroup.mk x.1 := by
  let q := QuotientGroup.mk' U.toSubgroup
  let j := F.G.subtype.comp (Dec v).subtype
  let L : LimitField p := F.K ⊓ ⟨(q.comp j).range.comap q, Subgroup.isOpen_mono ((QuotientGroup.ker_mk' _).ge.trans (q.ker_le_comap _)) U.isOpen⟩
  have ex (x : L.toSubgroup) : ∃ g, q (j g) = q x ∧ (↑x ∈ v.place.D → j g = x) :=
    (em (↑x ∈ v.place.D)).elim (fun h => ⟨⟨⟨x, x.2.1⟩, h⟩, rfl, fun _ => rfl⟩) fun n => Exists.imp (fun _ h => ⟨h, n.elim⟩) x.2.2
  choose r a b using ex
  let i := j.codRestrict L.toSubgroup fun g => ⟨g.1.2, g, rfl⟩
  exact ⟨L, i, r, fun _ => rfl, fun g => Subtype.ext (Subtype.ext (b (i g) g.2)), fun x h => ⟨r x, Subtype.ext (b x h)⟩, a⟩

variable (χ c k) in
theorem exists_affine (q : N →ₗ[A] M) : ∃ s : AffineSubspace A (Dec v → N), ∀ x, x ∈ s ↔ Bounds χ c (fun g => q (x g)) k := by
  refine ⟨⟨{x | Bounds χ c (fun g => q (x g)) k}, fun r x y z a b d => ?_⟩, fun _ => .rfl⟩
  show Bounds χ c (fun g => q (r • (x g - y g) + z g)) k
  constructor <;> simp only [map_add, map_smul, map_sub]
  · exact ((a.cont.sub b.cont).const_smul r).add d.cont
  · intro g h; linear_combination (norm := module) r • a.rel g h - r • b.rel g h + d.rel g h

section
variable (hp : (p : A) ∈ maximalIdeal A) (ψ : ℤ_[p] →+* A) (hχ : Chr χ)
include hp hχ

theorem Two.killed (h : Two χ c) (d : Killed A M) (g₀ : Dec v) : ∃ u, Bounds χ c u (χ g₀ - ψ (eps p g₀.1.1)) := by
  obtain ⟨U, hU⟩ : ∃ U : OpenNormalSubgroup (𝔾 p), ∀ a b : Dec v, QuotientGroup.mk (s := U.toSubgroup) a.1.1 = QuotientGroup.mk b.1.1 →
      LinearMap.lsmul A M (χ b) = .lsmul A M (χ a) := by
    have d' : Killed A (M →ₗ[A] M) := d.imp fun n h r m x => LinearMap.ext fun i => h r m _
    refine (uniform (c := fun a _ => LinearMap.lsmul A M (χ a)) ((d'.const (hχ.1.map (LinearMap.lsmul A M))).comp_continuous continuous_fst)).imp fun U e a b m => ?_
    simpa only [mul_inv_cancel_left] using e (a⁻¹ * b) (QuotientGroup.eq.1 m) a 1
  obtain ⟨L, i, r, ei, ri, su, qr⟩ := exists_field v U
  obtain ⟨ρ, eρ⟩ : ∃ ρ : Representation A L.toSubgroup M, ∀ x, ρ x = .lsmul A M (χ (r x)) :=
    ⟨⟨⟨fun x => .lsmul A M (χ (r x)), (hU 1 _ (qr 1).symm).trans (by ext; simp)⟩,
      fun x y => (hU (r x * r y) _ (by simp only [Subgroup.coe_mul, QuotientGroup.mk_mul, qr])).trans (by rw [χ.map_mul]; exact LinearMap.ext (mul_smul _ _))⟩, fun _ => rfl⟩
  have mem (g : Dec v) : (i g).1 ∈ v.place.D := by rw [ei]; exact g.2
  have h' := h.map (LinearMap.lsmul A M (χ g₀ - ψ (eps p g₀.1.1)))
  obtain ⟨V, hV⟩ := uniform (d.const h.cont)
  obtain ⟨W, hW⟩ := uniform (c := fun a b => c b a) ((d.const h.cont).comp_continuous continuous_swap)
  have hc : (fun a b => (χ g₀ - ψ (eps p g₀.1.1)) • c (r a) (r b)) ∈ Z2 ρ v.place.D := by
    refine ⟨⟨V ⊓ W, fun a b x y ha hb hx hy => ?_⟩, fun a b x ha hb hx => ?_⟩ <;> obtain ⟨a, rfl⟩ := su a ha <;> obtain ⟨b, rfl⟩ := su b hb <;> obtain ⟨x, rfl⟩ := su x hx
    · obtain ⟨y, rfl⟩ := su y hy
      simp only [← map_mul, ri, ei]
      intro m n; rw [hV x m.1, hW y n.2]
    · simp only [← map_mul, eρ, ri]; exact h'.rel a b x
  obtain ⟨T, ⟨X, s⟩, e⟩ := (trace_eq_zero_iff (ρ := ρ) (fun m => ⟨U, fun g u => by
      rw [eρ, hU 1 (r g) ((qr g).trans ((QuotientGroup.eq_one_iff _).2 u)).symm]; simp⟩) (d.tors hp) hc).1 <| by
    have o (m : M) : (coinvRel ρ v.place).mkQ ((χ g₀ - ψ (eps p g₀.1.1)) • m) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨i g₀, m, mem _, by rw [d.pmul hp ψ, eρ, ri, ei, sub_smul]; rfl⟩)
    refine (inv_eq_zero_iff (isTwist_twist _ _) (PoitouTate₃.z2_mkQ (d.tors hp) hc)).2 ?_
    simp only [o]; exact Submodule.zero_mem _
  have : CompactSpace (Dec v) := isCompact_iff_compactSpace.1 (v.place.isClosed_D.preimage continuous_subtype_val).isCompact
  refine ⟨fun g => T (i g), .of_isLocallyConstant ((IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_), fun a b => ?_⟩
  · filter_upwards [(X.isOpen.preimage (f := fun b : Dec v => (a⁻¹ * b).1.1) (by fun_prop)).mem_nhds (x := a) (by simp)] with b m
    simpa only [← map_mul, mul_inv_cancel_left] using s (i a) (i (a⁻¹ * b)) (mem _) (mem _) (by rw [ei]; exact m)
  · simpa only [← map_mul, eρ, ri, LinearMap.lsmul_apply] using e (i a) (i b) (mem _) (mem _)

variable (B : LocBasis v)
include B

theorem artinian (d : Killed A M) [IsArtinian A M] [Module.Finite A M] :
    ∃ W : Submodule A (Dec v → M), IsArtinian A W ∧ ∀ {c x y k}, Bounds χ c x k → Bounds χ c y k → (fun g => x g - y g) ∈ W := by
  let W : Submodule A (Dec v → M) :=
    { carrier := {z | IsCont A z ∧ ∀ a b, z (a * b) = z a + χ a • z b}
      zero_mem' := ⟨.const 0, by simp⟩
      add_mem' := fun x y => ⟨x.1.add y.1, fun a b => by simp only [Pi.add_apply, x.2, y.2]; module⟩
      smul_mem' := fun r _ x => ⟨x.1.const_smul r, fun a b => by simp only [Pi.smul_apply, x.2]; module⟩ }
  refine ⟨W, isArtinian_of_injective (LinearMap.funLeft A M (fun o : Option _ => o.elim B.s B.g) ∘ₗ W.subtype) ((injective_iff_map_eq_zero _).2 ?_),
    fun x y => ⟨x.1.sub y.1, fun a b => by linear_combination (norm := module) x.2 a b - y.2 a b⟩⟩
  rintro ⟨z, cz, mul⟩ e
  suffices ∀ g, z g ∈ maximalIdeal A • Submodule.span A (.range z) from Subtype.ext <| funext fun g => Submodule.span_eq_bot.1
    (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (IsNoetherian.noetherian _) (Submodule.span_le.2 (Set.range_subset_iff.2 this)) (maximalIdeal_le_jacobson _)) _ ⟨g, rfl⟩
  have o {a} (m : a ∈ maximalIdeal A) (g) : a • z g ∈ maximalIdeal A • Submodule.span A (.range z) := Submodule.smul_mem_smul m (Submodule.subset_span ⟨g, rfl⟩)
  generalize maximalIdeal A • Submodule.span A (.range z) = V at o
  let f : Dec v →* Multiplicative (M ⧸ V) := .mk' (fun g => .ofAdd (V.mkQ (z g))) fun a b =>
    (Submodule.Quotient.eq V (x := z (a * b)) (y := z a + z b)).2 (by simpa [mul, sub_smul] using o (hχ.2 a) b)
  have := B.gen _ f ((d.const cz).comp fun m => Multiplicative.ofAdd (V.mkQ m)) <| by
    rintro ⟨_, g, rfl⟩
    exact ⟨1, Subtype.ext ((Submodule.Quotient.mk_eq_zero V (x := p ^ 1 • z g)).2 (by simpa [Nat.cast_smul_eq_nsmul] using o hp g))⟩
  refine fun g => (Submodule.Quotient.mk_eq_zero V).1 ((Subgroup.closure_le ⊥).2 ?_ (this.le ⟨g, rfl⟩))
  rintro _ (rfl | ⟨i, rfl⟩)
  exacts [congrArg V.mkQ (congrFun e none), congrArg V.mkQ (congrFun e (some i))]

theorem Two.finite [Module.Finite A M] (h : Two χ c) (g₀ : Dec v) : ∃ u, Bounds χ c u (χ g₀ - ψ (eps p g₀.1.1)) := by
  have ex (n : ℕ) := (h.map (Model.fil A M n).mkQ).killed hp ψ hχ (LocalPair.killed_quot n) g₀
  generalize χ g₀ - ψ (eps p g₀.1.1) = k at ex
  choose s hs using fun n => exists_affine χ (fun a b => (Model.fil A M n).mkQ (c a b)) k (Model.fil A M n).mkQ
  obtain ⟨z, hz⟩ := Sha.mittag (F := fun n => Dec v → M ⧸ Model.fil A M n) (fun n => (Model.fil A M n).mkQ.compLeft _) s
    (fun m n l x h => (hs m x).2 (((hs n x).1 h).map (Submodule.factor (Model.fil_anti l)) :))
    (fun n => by
      obtain ⟨u, w⟩ := ex n
      obtain ⟨u, rfl⟩ := (Submodule.mkQ_surjective _).comp_left u
      exact ⟨u, (hs _ _).2 w⟩)
    fun n => by
      have := Sha.isArtinian_quot A M n
      obtain ⟨W, a, b⟩ := artinian (M := M ⧸ Model.fil A M n) hp hχ B (LocalPair.killed_quot n)
      exact ⟨W, a, fun x hx y hy => (b ((hs n x).1 hx) ((hs n y).1 hy) :)⟩
  choose u e using fun g => Model.fil_complete (A := A) (z · g) fun m n l => by
    induction n, l using Nat.le_induction with
    | base => simp
    | succ n l ih => simpa using sub_mem ih (Model.fil_anti l ((Submodule.Quotient.eq _).1 (congrFun (hz n).2 g)))
  have e (g n) : (Model.fil A M n).mkQ (z n g) = (Model.fil A M n).mkQ (u g) := (Submodule.Quotient.eq _).2 (e g n)
  have b (n : ℕ) := (hs _ _).1 (hz n).1
  simp only [e] at b
  refine ⟨u, isCont_iff_of_finite.2 fun n g => ?_, fun x y => sub_eq_zero.1 (IsCont.krull (A := A) Module.Finite.fg_top fun n => ?_)⟩
  · exact (((LocalPair.killed_quot n).const (b n).cont).eventually_eq g).mono fun _ => (Submodule.Quotient.eq _).1
  · exact (Submodule.Quotient.eq (Model.fil A M n)).1 ((b n).rel x y)

theorem Two.solve (h : Two χ c) (g₀ : Dec v) : ∃ u, Bounds χ c u (χ g₀ - ψ (eps p g₀.1.1)) := by
  obtain ⟨N, fg, m, -⟩ := h.cont
  have := Module.Finite.iff_fg.2 fg
  obtain ⟨u, b⟩ := Two.finite hp ψ hχ B (M := N) (c := fun a b => ⟨c a b, m (a, b)⟩)
    ⟨.of_injective N.subtype N.injective_subtype h.cont, fun a b d => Subtype.ext (h.rel a b d)⟩ g₀
  exact ⟨_, b.map N.subtype⟩
end

variable {κ G : Type} [Field κ] [Algebra A κ] [Group G] [TopologicalSpace G]

variable (A) in
def NoExt (x y : G → κ) : Prop := ∀ c : G → G → κ, (IsCont A fun z : G × G => c z.1 z.2) → (∀ a b d, c (a * b) d + y d * c a b = x a * c b d + c a (b * d)) →
  ∃ u : G → κ, IsCont A u ∧ ∀ a b, c a b = x a * u b - u (a * b) + y b * u a

theorem noExt (hp : (p : A) ∈ maximalIdeal A) (ψ : ℤ_[p] →+* A) (hχ : Chr χ) (hχ' : Chr χ') (hF : F.F1) (w : Wild v) (inj : Injective (algebraMap A κ))
    (ne : ∃ g, χ g ≠ ψ (eps p g.1.1) * χ' g) : NoExt A (fun g => algebraMap A κ (χ g)) fun g => algebraMap A κ (χ' g) := by
  intro c cc rel
  obtain ⟨g₀, ne⟩ := ne
  have ci := hχ'.1.comp continuous_inv
  obtain ⟨ω, hω, eω⟩ : ∃ ω : Dec v →* A, Chr ω ∧ ∀ g, ω g = χ g * χ' g⁻¹ :=
    ⟨⟨⟨fun g => χ g * χ' g⁻¹, by simp⟩, fun a b => by simp only [mul_inv_rev, map_mul]; ring⟩, ⟨hχ.1.mul ci, fun g => by
      have := (maximalIdeal A).mul_sub_mul_mem (hχ.2 g) (hχ'.2 g⁻¹); rwa [mul_one] at this⟩, fun _ => rfl⟩
  have inv (g : Dec v) : algebraMap A κ (χ' g⁻¹) = (algebraMap A κ (χ' g))⁻¹ := map_inv ((algebraMap A κ).toMonoidHom.comp χ') g
  have n (g : Dec v) : algebraMap A κ (χ' g) ≠ 0 := (((Group.isUnit g).map χ').map _).ne_zero
  obtain ⟨u, cu, e⟩ := Two.solve hp ψ hω (nonempty_locBasis hF w).some (c := fun a b => c a b * algebraMap A κ (χ' (a * b)⁻¹))
    ⟨cc.mul ((ci.comp continuous_mul).algebraMap κ), fun a b d => by
      simp only [Algebra.smul_def, eω, map_mul, inv]
      have := n a; have := n b; have := n d
      field_simp; linear_combination rel a b d⟩ g₀
  have k0 : algebraMap A κ (ω g₀ - ψ (eps p g₀.1.1)) ≠ 0 := (map_ne_zero_iff _ inj).2 fun h => ne (by rw [← sub_eq_zero.1 h, eω, mul_assoc, ← map_mul]; simp)
  generalize ω g₀ - ψ (eps p g₀.1.1) = k at k0 e
  refine ⟨fun g => u g * algebraMap A κ (χ' g) * (algebraMap A κ k)⁻¹, (cu.mul (hχ'.1.algebraMap κ)).mul (.const _), fun a b => ?_⟩
  have := n a; have := n b; have e := e a b
  simp only [Algebra.smul_def, eω, map_mul, inv] at e ⊢
  field_simp at e ⊢; linear_combination e

variable [IsTopologicalGroup G] {Λ R U ι : Type} [CommRing Λ] [IsCNL Λ] [CommRing R] [CommRing U] [Algebra Λ R] [Algebra Λ U] [Fintype ι] [DecidableEq ι]
  {f : R →+* U} {res : U →+* κ} {ε : κ →+ R} (sm : Smo.Small Λ A f res ε) {w : ι → ι → ι → R}

variable (w) in
structure Consts : Prop where
  left : ∀ i k, w i i k = 1
  right : ∀ i k, w i k k = 1
  assoc : ∀ i a b k, w i a b * w i b k = w a b k * w i a k

variable (w) in
def defect (Y : G → ι → ι → R) (a b : G) (i k : ι) : R := ∑ m, w i m k * Y a i m * Y b m k - Y (a * b) i k

theorem Consts.rel (hw : Consts w) (Y : G → ι → ι → R) (a b d i k) : defect w Y (a * b) d i k + ∑ m, w i m k * (Y d m k * defect w Y a b i m) =
    ∑ m, w i m k * (Y a i m * defect w Y b d m k) + defect w Y a (b * d) i k := by
  have : ∑ m, ∑ j, w i m k * (Y d m k * (w i j m * Y a i j * Y b j m)) = ∑ m, ∑ j, w i m k * (Y a i m * (w m j k * Y b m j * Y d j k)) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by linear_combination Y a i m * Y b m j * Y d j k * hw.assoc i m j k)
  simp only [defect, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, this]
  simp only [mul_assoc, mul_comm (Y d _ _) (Y (a * b) _ _)]; ring

include sm in
theorem lift_blocks (hw : Consts w) {h β : ι → ℤ} (inj : Injective h) (mono : ∀ i k, h i ≤ h k → β i ≤ β k) {X : G → ι → ι → U} {Z : G → ι → ι → R}
    (cX : ∀ i k, IsCont Λ (X · i k)) (cZ : ∀ i k, IsCont Λ (Z · i k)) (mX : ∀ a b i k, X (a * b) i k = ∑ m, f (w i m k) * X a i m * X b m k)
    (mZ : ∀ a b i k, Z (a * b) i k = ∑ m, w i m k * Z a i m * Z b m k) (tX : ∀ g i k, h k < h i → res (X g i k) = 0) (tZ : ∀ g i k, β k < β i → Z g i k = 0)
    (fZ : ∀ g i k, β k ≤ β i → f (Z g i k) = X g i k) (no : ∀ i k, β i < β k → NoExt A (fun g => res (X g i i)) fun g => res (X g k k)) :
    ∃ Y : G → ι → ι → R, (∀ i k, IsCont Λ (Y · i k)) ∧ (∀ g i k, f (Y g i k) = X g i k) ∧ (∀ g i k, β k ≤ β i → Y g i k = Z g i k) ∧
      ∀ a b i k, Y (a * b) i k = ∑ m, w i m k * Y a i m * Y b m k := by
  suffices ∀ n : ℕ, ∃ Y : G → ι → ι → R, (∀ i k, IsCont Λ (Y · i k)) ∧ (∀ g i k, f (Y g i k) = X g i k) ∧ (∀ g i k, β k ≤ β i → Y g i k = Z g i k) ∧
      ∀ a b i k, β k ≤ β i ∨ h k < h i + n → defect w Y a b i k = 0 by
    obtain ⟨n, l⟩ := Finite.exists_le fun x : ι × ι => (h x.2 - h x.1).toNat
    obtain ⟨Y, a, b, c, d⟩ := this (n + 1)
    exact ⟨Y, a, b, c, fun a b i k => (sub_eq_zero.1 (d a b i k (.inr (by have := l (i, k); dsimp only at this; omega)))).symm⟩
  intro n
  induction n with
  | zero =>
    choose s fs cs using fun i k => Sha.exists_section (cX i k) (AlgHom.toLinearMap ⟨f, sm.alg⟩) sm.onto
    refine ⟨fun g i k => if β k ≤ β i then Z g i k else s i k (X g i k), fun i k => ?_, fun g i k => ?_, fun g i k l => if_pos l, fun a b i k o => ?_⟩
    · by_cases l : β k ≤ β i <;> simp only [l, if_true, if_false]; exacts [cZ i k, cs i k]
    · dsimp only; split_ifs with l; exacts [fZ g i k l, fs i k _]
    have l : β k ≤ β i := by have := mono k i; omega
    rw [defect, if_pos l, mZ, sub_eq_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    exacts [rfl, by simp [tZ a i m (by omega)], by simp [tZ b m k (by omega)], by omega]
  | succ n ih =>
  obtain ⟨Y, cY, fY, eY, dY⟩ := ih
  choose c hc using fun a b i k => (sm.ker (defect w Y a b i k)).1 (by simp [defect, fY, mX])
  have sums (u : ι → ι → κ) (z : ∀ i k, β k ≤ β i ∨ h k < h i + n → ε (u i k) = 0) (g i k) (o : β k ≤ β i ∨ h k ≤ h i + n) :
      ∑ m, w i m k * (Y g i m * ε (u m k)) = ε (res (X g i i) * u i k) ∧ ∑ m, w i m k * (Y g m k * ε (u i m)) = ε (res (X g k k) * u i k) := by
    refine ⟨(Fintype.sum_eq_single i fun m ne => ?_).trans (by rw [hw.left, one_mul, sm.mul, fY]),
      (Fintype.sum_eq_single k fun m ne => ?_).trans (by rw [hw.right, one_mul, sm.mul, fY])⟩ <;> obtain l | l := (inj.ne ne).lt_or_gt
    · simp [sm.mul, fY, tX _ _ _ l]
    · simp [z m k (by have := mono i m; omega)]
    · simp [z i m (by have := mono m k; omega)]
    · simp [sm.mul, fY, tX _ _ _ l]
  have c0 (a b i k) (o : β k ≤ β i ∨ h k < h i + n) := (hc a b i k).trans (dY a b i k o)
  have ex (i k : ι) : ∃ u : G → κ, IsCont A u ∧ (β k ≤ β i ∨ h k < h i + n → ∀ g, ε (u g) = 0) ∧
      (β k ≤ β i ∨ h k ≤ h i + n → ∀ a b, defect w Y a b i k = ε (res (X a i i) * u b - u (a * b) + res (X b k k) * u a)) := by
    by_cases o : β i < β k ∧ h k = h i + n
    swap
    · exact ⟨0, .const 0, by simp, fun _ a b => by simp [dY a b i k (by omega)]⟩
    obtain ⟨u, cu, e⟩ := no i k o.1 (c · · i k) ((sm.cont _).2 (by
      simp only [hc, defect]
      exact .sub (.sum _ fun m _ => ((IsCont.const _).mul ((cY i m).comp continuous_fst)).mul ((cY m k).comp continuous_snd)) ((cY i k).comp continuous_mul)))
      fun a b d => sm.inj (by
        rw [map_add, map_add, ← (sums _ (c0 a b) d i k (.inr o.2.le)).2, ← (sums _ (c0 b d) a i k (.inr o.2.le)).1]
        simp only [hc]; exact hw.rel Y a b d i k)
    exact ⟨u, cu, fun _ _ => by omega, fun _ a b => by rw [← hc, e]⟩
  choose u cu u0 du using ex
  refine ⟨fun g i k => Y g i k - ε (u i k g), fun i k => (cY i k).sub ((sm.cont _).1 (cu i k)), fun g i k => by simp [fY, sm.zero],
    fun g i k l => by simp only [u0 i k (.inl l), eY g i k l, sub_zero], fun a b i k o => ?_⟩
  have o : β k ≤ β i ∨ h k ≤ h i + n := by omega
  have e := du i k o a b
  rw [map_add, map_sub, ← (sums (u · · b) (fun i k o => u0 i k o b) a i k o).1, ← (sums (u · · a) (fun i k o => u0 i k o a) b i k o).2, defect] at e
  have sq (x y : κ) : ε x * ε y = 0 := by simp [sm.mul, sm.zero]
  have t (m : ι) : w i m k * (Y a i m - ε (u i m a)) * (Y b m k - ε (u m k b)) =
      w i m k * Y a i m * Y b m k - w i m k * (Y a i m * ε (u m k b)) - w i m k * (Y b m k * ε (u i m a)) := by linear_combination w i m k * sq (u i m a) (u m k b)
  simp only [defect, t, Finset.sum_sub_distrib]
  linear_combination e

end ArtinAllFields.EF.LocTwo
