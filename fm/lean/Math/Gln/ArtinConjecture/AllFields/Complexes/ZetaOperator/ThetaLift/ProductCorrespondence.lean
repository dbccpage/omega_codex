import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.Basic
import Gln.ArtinConjecture.AllFields.Chains.CrossProductLift
import Gln.ArtinConjecture.AllFields.Chains.CorrespondenceProduct
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.Zeta.ZetaThetaLift.ThetaLiftLevi
open Ch Sys
open Cx.Lc (IsSch)
variable {R G Γ 𝔾 I J B G' Γ' 𝔾' I' J' B' B₂ : Type} [CommRing R] [Group G] [Group Γ] [Group 𝔾] [TopologicalSpace 𝔾] [IsTopologicalGroup 𝔾]
  [Group G'] [Group Γ'] [Group 𝔾'] [TopologicalSpace 𝔾'] [IsTopologicalGroup 𝔾'] [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B']
  [AddCommGroup B₂] [Module R B₂] {C : CorrespondenceFibre₃ G Γ 𝔾 I} {C' : CorrespondenceFibre₃ G' Γ' 𝔾' I'} {Ψ : Sys R Γ J B} {Ψ' : Sys R Γ' J' B'} {Ψ₂ : Sys R (Γ × Γ') (J × J') B₂}
  {V : Subgroup 𝔾} {V' : Subgroup 𝔾'} {𝒮 : Submodule R B} {𝒮' : Submodule R B'} {𝒮₂ : Submodule R B₂} {β : B →ₗ[R] B' →ₗ[R] B₂}

def tens (b : B) : (𝔾 → R) →ₗ[R] 𝔾 → B := ⟨⟨fun h y => h y • b, fun _ _ => funext fun _ => add_smul ..⟩, fun _ _ => funext fun _ => mul_smul ..⟩

def bx (β : B →ₗ[R] B' →ₗ[R] B₂) : (𝔾 → B) →ₗ[R] (𝔾' → B') →ₗ[R] 𝔾 × 𝔾' → B₂ := by
  refine .mk₂ R (fun φ ψ y => β (φ y.1) (ψ y.2)) ?_ ?_ ?_ ?_ <;> intros <;> ext <;> simp

variable (R B) in
abbrev sc : B →ₗ[R] R →ₗ[R] B := (LinearMap.lsmul R B).flip

def cur (φ : 𝔾 × 𝔾' → B) (b : 𝔾') (a : 𝔾) : B := φ (a, b)

@[simp] theorem tens_apply (b : B) (h : 𝔾 → R) (y) : tens b h y = h y • b := rfl
@[simp] theorem externalProduct_apply (φ : 𝔾 → B) (ψ : 𝔾' → B') (y) : bx β φ ψ y = β (φ y.1) (ψ y.2) := rfl

theorem tens_mem {b} (m : b ∈ 𝒮) {h : 𝔾 → R} (k : h ∈ schwartzOnQuotient (R := R) V ⊤) : tens b h ∈ schwartzOnQuotient V 𝒮 :=
  comp_mem_schwartzOnQuotient k (· • b) (zero_smul _ _) fun r _ => 𝒮.smul_mem r m

theorem bx_mem_sch_prod {φ ψ} (a : φ ∈ schwartzOnQuotient V 𝒮) (b : ψ ∈ schwartzOnQuotient V' 𝒮') (h : ∀ x ∈ 𝒮, ∀ y ∈ 𝒮', β x y ∈ 𝒮₂) : bx β φ ψ ∈ schwartzOnQuotient (V.prod V') 𝒮₂ := by
  refine ⟨⟨(a.1.smooth.comp_continuous continuous_fst).comp₂ (b.1.smooth.comp_continuous continuous_snd) (β · ·),
    .intro (IsCompact.prod a.1.compact b.1.compact) fun y n => ?_, Set.subset_univ _⟩, fun y => h _ (a.2.1 _) _ (b.2.1 _),
    fun u m y => congrArg₂ (β · ·) (a.2.2 _ m.1 _) (b.2.2 _ m.2 _)⟩
  obtain n | n := not_and_or.1 n <;> simp [image_eq_zero_of_notMem_tsupport n]

theorem cur_mem_sch_sch {φ} (m : φ ∈ schwartzOnQuotient (V.prod V') 𝒮) : cur φ ∈ schwartzOnQuotient V' (schwartzOnQuotient V 𝒮) := by
  have c := m.1.compact.isCompact.image continuous_fst
  have z (b a) (n : a ∉ Prod.fst '' tsupport φ) : φ (a, b) = 0 := image_eq_zero_of_notMem_tsupport fun k => n ⟨_, k, rfl⟩
  refine ⟨⟨(IsLocallyConstant.iff_eventually_eq _).2 fun b => ?_, .intro (m.1.compact.isCompact.image continuous_snd) fun b n => funext fun a =>
      image_eq_zero_of_notMem_tsupport (f := φ) fun k => n ⟨_, k, rfl⟩, Set.subset_univ _⟩,
    fun b => ⟨⟨m.1.smooth.comp_continuous (.prodMk_left b), .intro c (z b), Set.subset_univ _⟩, fun _ => m.2.1 _,
      fun u k a => by simpa [cur] using m.2.2 (u, 1) ⟨k, V'.one_mem⟩ (a, b)⟩,
    fun u k b => funext fun a => by simpa [cur] using m.2.2 (1, u) ⟨V.one_mem, k⟩ (a, b)⟩
  refine (c.eventually_forall_of_forall_eventually (P := fun b' a => φ (a, b') = φ (a, b)) fun a _ => ?_).mono
    fun b' e => funext fun a => (em _).elim (e a) fun n => (z b' a n).trans (z b a n).symm
  filter_upwards [(m.1.smooth.comp_continuous continuous_swap).eventually_eq (b, a),
    (m.1.smooth.comp_continuous (f := fun y : 𝔾' × 𝔾 => (y.2, b)) (by fun_prop)).eventually_eq (b, a)] with y p q using p.trans q.symm

@[elab_as_elim] theorem schwartzOnQuotient_induction {P : (𝔾 → B) → Prop} {φ} (m : φ ∈ schwartzOnQuotient V 𝒮) (gen : ∀ b ∈ 𝒮, ∀ h : 𝔾 → R, h ∈ schwartzOnQuotient (R := R) V ⊤ → P (tens b h))
    (add : ∀ φ ∈ schwartzOnQuotient V 𝒮, ∀ ψ ∈ schwartzOnQuotient V 𝒮, P φ → P ψ → P (φ + ψ)) : P φ := by
  have e : φ = ∑ b ∈ m.1.finite.toFinset.erase 0, tens (R := R) b fun y => if φ y = b then 1 else 0 := by
    ext y; by_cases h : φ y = 0 <;> simp [h]
  rw [e]
  refine (Finset.sum_induction _ (fun φ => φ ∈ schwartzOnQuotient V 𝒮 ∧ P φ) (fun _ _ a b => ⟨add_mem a.1 b.1, add _ a.1 _ b.1 a.2 b.2⟩)
    ⟨zero_mem _, by simpa using gen 0 (zero_mem _) 0 (zero_mem _)⟩ fun b k => ?_).2
  obtain ⟨n, y, rfl⟩ : b ≠ 0 ∧ ∃ y, φ y = b := by simpa using k
  have := comp_mem_schwartzOnQuotient (𝒮' := ⊤) m (fun b => if b = φ y then (1 : R) else 0) (if_neg n.symm) fun _ _ => trivial
  exact ⟨tens_mem (m.2.1 y) this, gen _ (m.2.1 y) _ this⟩

theorem isPairing (v : C.Valid) (w : Ψ.Valid) : IsPairing (C.tot (triv R Ψ.act)) Ψ (C.tot Ψ) tens where
  scalar := v.tot (valid_triv w)
  base := w
  valid := v.tot w
  same := rfl
  snd _ _ := rfl
  lin _ _ := .of_comb fun r a _ b _ => LinearMap.ext fun h => funext fun y => by simp [smul_comm r]
  eqv γ _ _ b _ _ a _ := funext fun y => ((w.lin γ.2).map_smul _ b).symm
  sub s b r a m n o k := CorrespondenceFibre₃.mem_sub.2 ((CorrespondenceFibre₃.mem_sub.1 k).imp
    (tens_mem (w.sub_anti (t := r.map Prod.snd) (by simpa) (List.forall_mem_map.2 o) m)) (.imp_right (by simp +contextual)))
  null s b r a m n o _ z := CorrespondenceFibre₃.mem_null.2 (z.elim (fun z => (CorrespondenceFibre₃.mem_null.1 z).imp_right (by simp +contextual))
    fun z => .inr fun y => Submodule.smul_mem _ (a y) (w.null_anti (by simpa) (List.forall_mem_map.2 o) z))

theorem ofFibre (v : C.Valid) (w : Ψ.Valid) : (C.tot (triv R Ψ.act)).OfFibre := by
  refine ⟨by simp [w.act_one], fun s t l => ⟨?_, ?_⟩⟩
  · exact fun _ m => CorrespondenceFibre₃.mem_sub.2 ((CorrespondenceFibre₃.mem_sub.1 m).imp_right (.imp_left (v.fib.admissibleAnti₂ l)))
  · exact fun _ m => CorrespondenceFibre₃.mem_null.2 ((CorrespondenceFibre₃.mem_null.1 m).imp_left (v.fib.bd_anti l))

variable (R C) in
theorem isMap_shift (act : Γ → J → J) (m : 𝔾) : (C.cov R act).IsMap (C.fibre R ⊥) id Prod.fst fun h y => h (y * m) :=
  have a := CorrespondenceFibre₃.isMap_fst (R := R) (C := C) (act := act)
  have b := CorrespondenceFibre₃.isMap_right (R := R) (C := C) (V := C.V) (V' := ⊥) m (by simp)
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => by ext; simp [mul_assoc],
    fun s n h k => List.map_id (s.map Prod.fst) ▸ b.sub _ (by simpa) h (a.sub s n h k),
    fun s n h k z => List.map_id (s.map Prod.fst) ▸ b.null _ (by simpa) h (a.sub s n h k) (a.null s n h k z)⟩

variable (C C') in
@[simps] def prod : CorrespondenceFibre₃ (G × G') (Γ × Γ') (𝔾 × 𝔾') (I × I') := ⟨C.𝔉.prod C'.𝔉, C.l.prodMap C'.l, C.r.prodMap C'.r, C.V.prod C'.V⟩

variable (v : C.Valid) (v' : C'.Valid)
include v v'

theorem valid : (prod C C').Valid := ⟨valid_prod v.fib v'.fib, fun _ _ m => Prod.ext (v.comm _ _ m.1) (v'.comm _ _ m.2)⟩

theorem isCross (b : IsCross Ψ Ψ' Ψ₂ id id β) : IsCross (C.tot Ψ) (C'.tot Ψ') ((prod C C').tot Ψ₂) Cross.mid Cross.mid (bx β) := by
  refine ⟨v.tot b.left, v'.tot b.right, (valid v v').tot b.valid, fun γ i => Prod.ext rfl (b.act (γ.1.2, γ.2.2) (i.1.2, i.2.2)),
    fun γ _ _ => funext fun _ => b.eqv (γ.1.2, γ.2.2) _ _, fun r n φ p ψ q => ?_, fun r n φ p ψ q => ?_⟩
  all_goals
    have sub := b.sub (r.map fun i => (i.1.2, i.2.2)) (by simpa)
    have null := b.null (r.map fun i => (i.1.2, i.2.2)) (by simpa)
    simp only [CorrespondenceFibre₃.mem_sub, CorrespondenceFibre₃.mem_null, prod_𝔉, Fib.prod_ok, Fib.prod_bd, List.map_map] at p q sub null ⊢
  · refine ⟨bx_mem_sch_prod p.1 q.1 sub, ?_⟩
    obtain rfl | p := p.2.symm
    · simp
    exact q.2.imp (⟨p, ·⟩) (by simp +contextual)
  · rintro ((z | z) | z | z)
    exacts [.inl (.inl z), .inr fun y => null _ (p.1.2.1 _) _ (q.1.2.1 _) (.inl (z _)), .inl (.inr z),
      .inr fun y => null _ (p.1.2.1 _) _ (q.1.2.1 _) (.inr (z _))]

theorem isCross_fibre : IsCross (C.fibre R ⊥) (C'.fibre R ⊥) ((prod C C').fibre R ⊥) id id (bx (sc R R)) := by
  refine ⟨v.fibre, v'.fibre, (valid v v').fibre, fun _ _ => rfl, fun _ _ _ => rfl, fun r _ => ?_, fun r _ φ _ ψ _ => ?_⟩
  · by_cases p : C.𝔉.ok (r.map Prod.fst) <;> by_cases q : C'.𝔉.ok (r.map Prod.snd) <;> simp [p, q]
    exact fun _ a _ b => Subgroup.bot_prod_bot (G := 𝔾) (N := 𝔾') ▸ bx_mem_sch_prod a b fun _ _ _ _ => trivial
  · by_cases p : C.𝔉.bd (r.map Prod.fst) <;> by_cases q : C'.𝔉.bd (r.map Prod.snd) <;> simp +contextual [p, q, or_imp]

theorem exists_prod (b : IsCross Ψ Ψ' Ψ₂ id id β) {e e' F F'} (l : C.IsLift (R := R) Ψ.act e F) (l' : C'.IsLift (R := R) Ψ'.act e' F') (ev : Even e)
    (k : ∀ s t, Ψ.sub s ≤ Ψ.sub t) (k' : ∀ s t, Ψ'.sub s ≤ Ψ'.sub t) (k₂ : ∀ s t, Ψ₂.sub s ≤ Ψ₂.sub t) (nl : ∀ s, Ψ₂.null s ≤ Ψ₂.null (Cross.rect s)) :
    ∃ E, (prod C C').IsLift Ψ₂.act (e + e') E ∧
      Htpy R (e + e') ((prod C C').real Ψ₂ E ∘ b.map) ((isCross v v' b).map ∘ₗ TensorProduct.map (C.real Ψ F) (C'.real Ψ' F')) := by
  have a := isCross (β := sc R R) v v' ⟨valid_triv b.left, valid_triv b.right, valid_triv b.valid, b.act, fun _ _ _ => rfl,
    fun _ _ _ _ _ _ => trivial, by simp +contextual [or_imp]⟩
  have u : IsUnitLift _ Ψ.act id e F := ⟨⟨l.nil, l.deg, l.mem, l.eqv⟩, l.closed⟩
  have u' : IsUnitLift _ Ψ'.act id e' F' := ⟨⟨l'.nil, l'.deg, l'.mem, l'.eqv⟩, l'.closed⟩
  obtain ⟨E, n⟩ := a.exists_lift b u u' ev (ofFibre (valid v v') b.valid) fun _ _ => rfl
  refine ⟨E, ⟨⟨n.lift.nil, n.lift.deg, n.lift.mem, n.lift.eqv⟩, n.lift.closed, fun j m => ?_⟩, a.htpy_real b u u' ev (isCross v v' b)
    (isPairing v b.left) (isPairing v' b.right) (isPairing (valid v v') b.valid) k k' k₂ nl (by intros; ext; simp [mul_smul]) n⟩
  have c := isCross_fibre (R := R) v v'
  have key (m : 𝔾 × 𝔾') : ∃ x, Sys.map _ ((prod C C').fibre R ⊥) Prod.fst (fun h y => h (y * m)) (E [j]) =
      c.map (Sys.map _ _ Prod.fst id (F [j.1]) ⊗ₜ Sys.map _ _ Prod.fst id (F' [j.2])) + d x := by
    obtain ⟨z, -, -, hz⟩ := n.vertex j
    obtain ⟨x, hx⟩ := l.const j.1 m.1
    obtain ⟨y, hy⟩ := l'.const j.2 m.2
    have p : IsHom 0 ((C.cov R Ψ.act).map (C.fibre R ⊥) Prod.fst id) := by
      have := (isMap_shift R C Ψ.act 1).isHom a.cover.left c.left
      simp only [mul_one] at this
      exact this
    have q := isMap_shift R C' Ψ'.act m.2
    have r := isMap_shift R (prod C C') Ψ₂.act m
    have dx {w : (C'.fibre R ⊥).Ch} (h : d w = 0) : ∀ x : (C.fibre R ⊥).Ch, d (x ⊗ₜ[R] w) = d x ⊗ₜ w :=
      KunnethModels.ind c.left.isDifferentialGraded₂ (fun n x m => by simp [d_tmul c.left.isDifferentialGraded₂ c.right.isDifferentialGraded₂ m, h]) (by simp +contextual [TensorProduct.add_tmul])
    refine ⟨c.map (x ⊗ₜ Sys.map _ _ Prod.fst (fun h y => h (y * m.2)) (F' [j.2]) + Sys.map _ _ Prod.fst id (F [j.1]) ⊗ₜ y) -
      Sys.map _ _ Prod.fst (fun h y => h (y * m)) z, ?_⟩
    rw [map_sub, c.isHom.comm, map_add, dx (by simp [(q.isHom a.cover.right c.right).comm, l'.closed, ArtinSoluble.Z.K.cob_cons, l'.nil]) x,
      Cross.d_tmul' c.left.isDifferentialGraded₂ c.right.isDifferentialGraded₂ (k := 1) ev (by simpa using p.deg (l.deg [j.1])), p.comm, l.closed,
      (r.isHom a.cover.valid c.valid).comm, hz, map_sub, a.lift_vertex,
      a.cover.map_map c (isMap_shift R C Ψ.act m.1) q r (fun _ => rfl) fun _ _ => rfl, hx, hy]
    simp [ArtinSoluble.Z.K.cob_cons, l.nil, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  obtain ⟨x, hx⟩ := key m
  obtain ⟨y, hy⟩ := key 1
  simp only [mul_one] at hy
  exact ⟨x - y, by rw [Function.id_def, hx, hy, map_sub]; abel⟩

end ArtinAllFields.Zeta.ZetaThetaLift.ThetaLiftLevi
