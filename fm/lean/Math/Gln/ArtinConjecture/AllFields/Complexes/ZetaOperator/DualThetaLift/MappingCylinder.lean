import Gln.ArtinConjecture.AllFields.Chains.Index
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.DualThetaLift
open Ch
open ArtinSoluble.Z.K (map_cob cob_smul cob_zero)
variable {R Γ J M M₁ M₂ : Type} [CommRing R] [Group Γ] [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

theorem internal_of (Y : ℤ → AddSubgroup M) (π : ℤ → M →+ M) (h : ∀ n i, ∀ x ∈ Y i, π n x = if i = n then x else 0)
    (gen : ∀ Q : AddSubgroup M, (∀ n, Y n ≤ Q) → ∀ x, x ∈ Q) : DirectSum.IsInternal Y := by
  have k (n x) : π n (DirectSum.coeAddMonoidHom Y x) = x n := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i x => rw [DirectSum.coeAddMonoidHom_of, h n i _ x.2, DirectSum.coe_of_apply]; split_ifs <;> rfl
    | add x y a b => simp [a, b]
  exact ⟨fun x y e => DFinsupp.ext fun n => Subtype.ext ((k n x).symm.trans (e ▸ k n y)),
    gen (DirectSum.coeAddMonoidHom Y).range fun n x m => ⟨.of _ n ⟨x, m⟩, by simp⟩⟩

variable [DifferentialGrading M] [DifferentialGrading M₁] [DifferentialGrading M₂] {act : Γ → J → J}

variable (R act) in
@[simps] def points : Sys R Γ J R := ⟨act, fun _ r => r, fun _ => ⊤, fun _ => ⊥⟩

theorem valid_points {A : Type} [AddCommGroup A] [Module R A] {Φ : Sys R Γ J A} (v : Φ.Valid) : (points R Φ.act).Valid :=
  ⟨v.act_one, v.act_mul, v.free, fun _ => LinearMap.id.isLinear, by simp, by simp, by simp, by simp, by simp, by simp⟩

variable (R M act) in
structure Loc where
  τ : Representation R Γ M
  car : List J → Submodule R M
  ret : List J → M →ₗ[R] M
  isDifferentialGraded₄ : IsDifferentialGraded R M
  hom : ∀ γ, IsHom 0 (τ γ)
  mono : ∀ ⦃t s⦄, t ⊆ s → car t ≤ car s
  eqv : ∀ γ s, ∀ x ∈ car s, τ γ x ∈ car (s.map (act γ))
  ret_hom : ∀ s, IsHom 0 (ret s)
  ret_mem : ∀ s, s ≠ [] → ∀ x, ret s x ∈ car s
  ret_fix : ∀ s, ∀ x ∈ car s, ret s x = x

structure Loc.IsFam (L : Loc R M act) (e : ℤ) (F : List J → M) : Prop where
  nil : F [] = 0
  deg : ∀ s, F s ∈ DifferentialGrading.X (s.length - 1 + e)
  mem : ∀ s, F s ∈ L.car s
  eqv : ∀ γ s, F (s.map (act γ)) = L.τ γ (F s)

structure Loc.IsMor (L : Loc R M act) (L₁ : Loc R M₁ act) (e : ℤ) (i : M →ₗ[R] M₁) : Prop extends IsHom e i where
  τ : ∀ γ x, i (L.τ γ x) = L₁.τ γ (i x)
  ret : ∀ s x, i (L.ret s x) = L₁.ret s (i x)

theorem zigzag (v : (points R act).Valid) {L : Loc R M act} {L₁ : Loc R M₁ act} {L₂ : Loc R M₂ act} {g : ℕ} {D : ℤ} {i c} (hi : L.IsMor L₁ 0 i)
    (hc : L.IsMor L₂ (-g) c) (q : IsQuasiIsomorphism i) (ex : ∀ n > D, ExactAt M₂ n) {F₁ F₂} (h₁ : L₁.IsFam (D + g) F₁) (h₂ : L₂.IsFam D F₂)
    (c₁ : ∀ s, d (F₁ s) = cob F₁ s) (c₂ : ∀ s, d (F₂ s) = cob F₂ s)
    (top : ∀ j x y, x ∈ DifferentialGrading.X (D + g) → d x = 0 → i x = F₁ [j] + d y → ∃ z, d z = c x - F₂ [j]) :
    ∃ F H₁ H₂, L.IsFam (D + g) F ∧ L₁.IsFam (D + g + 1) H₁ ∧ L₂.IsFam (D + 1) H₂ ∧
      ∀ s, d (F s) = cob F s ∧ F₁ s = i (F s) + d (H₁ s) + cob H₁ s ∧ F₂ s = c (F s) + d (H₂ s) + cob H₂ s := by
  letI : DifferentialGrading (M × M₁ × M₂) := ⟨.mk' (fun z => (-d z.1, i z.1 + d z.2.1, c z.1 + d z.2.2)) fun _ _ => by ext <;> simp <;> abel,
    fun n => (DifferentialGrading.X (n - 1)).prod ((DifferentialGrading.X n).prod (DifferentialGrading.X (n - g)))⟩
  have dd (z : M × M₁ × M₂) : d z = (-d z.1, i z.1 + d z.2.1, c z.1 + d z.2.2) := rfl
  have cb (H : List J → M × M₁ × M₂) (s) : cob H s = (cob (fun t => (H t).1) s, cob (fun t => (H t).2.1) s, cob (fun t => (H t).2.2) s) := by
    induction s generalizing H <;> simp [ArtinSoluble.Z.K.cob_cons, *] <;> rfl
  have cast {N : Type} [AddCommGroup N] [DifferentialGrading N] {x : N} {a b} (m : x ∈ DifferentialGrading.X a) (e : a = b) : x ∈ DifferentialGrading.X b := e ▸ m
  have A := L.isDifferentialGraded₄; have B := L₁.isDifferentialGraded₄; have C := L₂.isDifferentialGraded₄
  have dg : IsDifferentialGraded R (M × M₁ × M₂) := by
    refine ⟨fun r x => by simp [dd, A.d_smul, B.d_smul, C.d_smul], fun r n x m => ⟨A.smul_mem r m.1, B.smul_mem r m.2.1, C.smul_mem r m.2.2⟩,
      fun x => by simp [dd, A.dd, B.dd, C.dd, hi.comm, hc.comm], fun {n x} m => ⟨AddSubgroup.neg_mem _ (A.d_mem m.1), add_mem (cast (hi.deg m.1) (by omega)) (B.d_mem m.2.1),
        add_mem (cast (hc.deg m.1) (by omega)) (cast (C.d_mem m.2.2) (by omega))⟩, ?_, fun n l => ?_⟩
    · refine internal_of _ (fun n => ((A.part (n - 1)).prodMap ((B.part n).prodMap (C.part (n - g)))).toAddMonoidHom) (fun n k x m => ?_) fun Q h x => ?_
      · by_cases e : k = n <;> simp [A.part_apply _ m.1, B.part_apply _ m.2.1, C.part_apply _ m.2.2, e]
      · have a := A.induct (p := fun x => (x, 0, 0) ∈ Q) (fun n x m => h (n + 1) ⟨cast m (by omega), zero_mem _, zero_mem _⟩)
          (fun _ _ a b => by simpa using add_mem a b) x.1
        have b := B.induct (p := fun x => (0, x, 0) ∈ Q) (fun n x m => h n ⟨zero_mem _, m, zero_mem _⟩) (fun _ _ a b => by simpa using add_mem a b) x.2.1
        have c := C.induct (p := fun x => (0, 0, x) ∈ Q) (fun n x m => h (n + g) ⟨zero_mem _, zero_mem _, cast m (by omega)⟩)
          (fun _ _ a b => by simpa using add_mem a b) x.2.2
        simpa [Prod.mk_zero_zero] using add_mem a (add_mem b c)
    · change AddSubgroup.prod _ (.prod _ _) = _
      simp [A.neg (n - 1) (by omega), B.neg n l, C.neg (n - g) (by omega)]
  let car (s) := (L.car s).prod ((L₁.car s).prod (L₂.car s))
  let τ := L.τ.prod (L₁.τ.prod L₂.τ)
  have pure {s n x} (ne : s ≠ []) (m : x ∈ car s) (k : x ∈ DifferentialGrading.X n) (e : ∃ y, d y = x) : Bounds (car s) n x := by
    obtain ⟨y, l, rfl⟩ := dg.exists_homog k e
    refine ⟨(L.ret s y.1, L₁.ret s y.2.1, L₂.ret s y.2.2), ⟨L.ret_mem s ne _, L₁.ret_mem s ne _, L₂.ret_mem s ne _⟩,
      ⟨cast ((L.ret_hom s).deg l.1) (add_zero _), cast ((L₁.ret_hom s).deg l.2.1) (add_zero _), cast ((L₂.ret_hom s).deg l.2.2) (add_zero _)⟩,
      Prod.ext (.trans ?_ (L.ret_fix s _ m.1)) (Prod.ext (.trans ?_ (L₁.ret_fix s _ m.2.1)) (.trans ?_ (L₂.ret_fix s _ m.2.2)))⟩ <;>
      simp [dd, hi.ret, hc.ret, (Loc.ret_hom _ s).comm]
  have K : (points R act).IsCarrier τ car (D + g) := by
    refine ⟨v, fun _ _ => .of_equiv (Submodule.topEquiv (R := R) (M := R)).symm, dg,
      fun γ => ⟨fun n x m => ⟨cast ((L.hom γ).deg m.1) (by omega), (L₁.hom γ).deg m.2.1, cast ((L₂.hom γ).deg m.2.2) (by omega)⟩,
        fun x => by simp [τ, dd, hi.τ, hc.τ, (Loc.hom _ γ).comm]⟩, fun t s _ l x m => ⟨L.mono l m.1, L₁.mono l m.2.1, L₂.mono l m.2.2⟩,
      fun γ s x m => ⟨L.eqv γ s _ m.1, L₁.eqv γ s _ m.2.1, L₂.eqv γ s _ m.2.2⟩, fun s ne _ n l x m k cl => pure ne m k ?_⟩
    simp only [dd, Prod.mk_eq_zero, neg_eq_zero] at cl
    obtain ⟨a, ka, ea⟩ := A.exists_homog k.1 (q.inj x.1 (-x.2.1) cl.1 (by rw [map_neg, neg_eq_of_add_eq_zero_left cl.2.1]))
    obtain ⟨b, y, eb, ey⟩ := q.surj (i a + x.2.1) (by simp [hi.comm, ea, cl])
    replace ey := congrArg (B.part (n + 0)) ey
    rw [← hi.deg.map_part A B, add_zero, map_add, B.part_self (add_mem (cast (hi.deg ka) (by omega)) k.2.1)] at ey
    obtain ⟨z, ez⟩ := ex (n - g) (by omega) (c a + x.2.2 - c (A.part n b))
      (sub_mem (add_mem (cast (hc.deg ka) (by omega)) k.2.2) (hc.deg (A.part_mem n b))) (by simp [hc.comm, ea, A.d_part, eb, cl])
    exact ⟨(A.part n b - a, -B.part (n + 1) y, z), by ext <;> simp [dd, A.d_part, B.d_part, ea, eb, ey, ez]; abel⟩
  have hF : (points R act).IsLift τ car (D + g) fun s r => r • (0, F₁ s, F₂ s) :=
    ⟨⟨by simp [h₁.nil, h₂.nil], fun s => ⟨fun _ _ _ _ => add_smul .., fun _ _ _ => mul_smul ..⟩,
      fun s r _ => dg.smul_mem r ⟨zero_mem _, h₁.deg s, cast (h₂.deg s) (by omega)⟩, fun s r _ => (car s).smul_mem r ⟨zero_mem _, h₁.mem s, h₂.mem s⟩,
      fun γ s r _ => by simp [points, τ, h₁.eqv, h₂.eqv]⟩, fun s r _ => by rw [dg.d_smul, cob_smul, cb]; simp [dd, c₁, c₂]⟩
  obtain ⟨H, h, e⟩ := K.exists_null hF fun j r m => pure (by simp) (hF.mem _ r m) (cast (hF.deg _ r m) (by simp)) (by
    obtain ⟨b, y, eb, ey⟩ := q.surj (F₁ [j]) (by simp [c₁, ArtinSoluble.Z.K.cob_cons, h₁.nil])
    replace ey := congrArg (B.part (D + g + 0)) ey
    rw [← hi.deg.map_part A B, add_zero, map_add, B.part_self (cast (h₁.deg [j]) (by simp))] at ey
    obtain ⟨z, ez⟩ := top j _ (B.part (D + g + 1) y) (A.part_mem _ b) (by simp [A.d_part, eb]) (by simp [ey, B.d_part])
    exact ⟨r • (A.part (D + g) b, -B.part (D + g + 1) y, -z), by rw [dg.d_smul]; congr 1; simp [dd, A.d_part, B.d_part, eb, ey, ez]⟩)
  refine ⟨fun s => (H s 1).1, fun s => (H s 1).2.1, fun s => (H s 1).2.2,
    ⟨by simp [h.nil], fun s => cast (h.deg s 1 trivial).1 (by omega), fun s => (h.mem s 1 trivial).1, fun γ s => congrArg (·.1) (h.eqv γ s 1 trivial)⟩,
    ⟨by simp [h.nil], fun s => (h.deg s 1 trivial).2.1, fun s => (h.mem s 1 trivial).2.1, fun γ s => congrArg (·.2.1) (h.eqv γ s 1 trivial)⟩,
    ⟨by simp [h.nil], fun s => cast (h.deg s 1 trivial).2.2 (by omega), fun s => (h.mem s 1 trivial).2.2, fun γ s => congrArg (·.2.2) (h.eqv γ s 1 trivial)⟩,
    fun s => ?_⟩
  have := e s 1 trivial
  simp only [one_smul, cb, dd, Prod.mk_add_mk, Prod.mk.injEq] at this
  exact ⟨neg_add_eq_zero.1 this.1.symm, this.2⟩

end ArtinAllFields.Zeta.DualThetaLift
