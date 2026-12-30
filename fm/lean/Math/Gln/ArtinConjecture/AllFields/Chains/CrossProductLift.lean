import Gln.ArtinConjecture.AllFields.Chains.CrossProduct
noncomputable section
open scoped TensorProduct
namespace ArtinAllFields.Ch
open ArtinSoluble.Z.K Shuffle Models Cross
variable {R G G' Γ Γ' Δ I J I' J' A B C A' B' C' A₂ B₂ C₂ M : Type} [CommRing R] [Group G] [Group G'] [Group Γ] [Group Γ'] [Group Δ]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']
  [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₂] [Module R B₂] [AddCommGroup C₂] [Module R C₂]

namespace Cross.Cone
variable [DifferentialGrading M]

scoped instance : DifferentialGrading (M × M) := ⟨.mk' (fun z => (-d z.1, z.1 + d z.2)) fun _ _ => by ext <;> simp <;> abel, fun n => (DifferentialGrading.X (n - 1)).prod (DifferentialGrading.X n)⟩

theorem d_eq (z : M × M) : d z = (-d z.1, z.1 + d z.2) := rfl

theorem isDifferentialGraded_prod (h : IsDifferentialGraded R M) : IsDifferentialGraded R (M × M) where
  d_smul := by simp [d_eq, h.d_smul]
  smul_mem r _ _ m := ⟨h.smul_mem r m.1, h.smul_mem r m.2⟩
  dd := by simp [d_eq, h.dd]
  d_mem m := ⟨AddSubgroup.neg_mem _ (h.d_mem m.1), AddSubgroup.add_mem _ m.1 (h.d_mem m.2)⟩
  neg n l := AddSubgroup.prod_eq_bot_iff.2 ⟨h.neg _ (by omega), h.neg n l⟩
  internal := by
    let c := DirectSum.coeAddMonoidHom (DifferentialGrading.X (M := M × M))
    have k (z n) : (h.part (n - 1)).prodMap (h.part n) (c z) = (z n).1 := by
      induction z using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero]; rfl
      | add x y a b => rw [map_add, map_add, a, b]; rfl
      | of i x =>
        rw [DirectSum.coeAddMonoidHom_of, LinearMap.prodMap_apply, h.part_apply _ x.2.1, h.part_apply _ x.2.2, DirectSum.coe_of_apply]
        by_cases e : i = n <;> simp [e]
    have r (n z) (m : z ∈ DifferentialGrading.X n) : z ∈ c.range := ⟨.of _ n ⟨z, m⟩, DirectSum.coeAddMonoidHom_of ..⟩
    have a : ∀ x : M, (x, 0) ∈ c.range := h.induct (fun n x m => r (n + 1) _ ⟨by simpa, AddSubgroup.zero_mem _⟩) fun x y a b => by simpa using add_mem a b
    have b : ∀ x : M, (0, x) ∈ c.range := h.induct (fun n x m => r n _ ⟨AddSubgroup.zero_mem _, m⟩) fun x y a b => by simpa using add_mem a b
    exact ⟨fun x y e => DFinsupp.ext fun n => Subtype.ext ((k x n).symm.trans ((congrArg _ e).trans (k y n))), fun z => by simpa using add_mem (a z.1) (b z.2)⟩

end Cross.Cone
namespace Sys

theorem IsCross.homotopy_of_alexanderWhitney [DifferentialGrading M] {Φ : Sys R Γ I A} {Ψ : Sys R Γ' J B} {Θ : Sys R Δ (I × J) C} {q μ e} (h : IsCross Φ Ψ Θ q id μ) (T : Θ.Ch →ₗ[R] M)
    (K : Φ.Ch ⊗[R] Ψ.Ch →ₗ[R] M) (hK : IsHom e K) (eq : ∀ r, ∀ a ∈ Φ.sub (r.map Prod.fst), ∀ b ∈ Ψ.sub (r.map Prod.snd), μ a b ∈ Θ.sub r →
      T (Θ.of r (μ a b)) = AlexanderWhitney (fun t u => K (Φ.of (t.map Prod.fst) a ⊗ₜ Ψ.of (u.map Prod.snd) b)) r) : Htpy R e (T ∘ h.map) K := by
  have u := KunnethModels.univ_pair h.left h.right
  have c := (KunnethModels.chain_alexanderWhitney I J).comp (KunnethModels.chain_eilenbergZilber I J)
  obtain ⟨f, g, -⟩ := c.exists h.left h.right u u
  refine .trans (.of_eq (u.ext (T ∘ₗ h.map).toAddMonoidHom (K ∘ₗ f).toAddMonoidHom fun x a ha b hb => ?_))
    (((c.htpy h.left h.right u f g).left hK).cast (zero_add e))
  refine (congrArg T (h.map_of (s := x.1.l) (t := x.2.l) ha hb)).trans (Eq.trans ?_ (congrArg K (g x a ha b hb).symm))
  simp only [map_eilenbergZilber₂, ev_b₁ (AlexanderWhitney fun t u : List (I × J) => b₂ (t.map Prod.fst) (u.map Prod.snd)), AlexanderWhitney, smul_zero, sub_zero, map_alexanderWhitney₂, map_alexanderWhitney,
    ev_b₂ (fun s t => Φ.of s a ⊗ₜ[R] Ψ.of t b) (by simp) (by simp)]
  refine eilenbergZilber_congr₂ fun r n _ p q => ?_
  have ha := h.left.sub_anti (t := r.map Prod.fst) (by simpa) (fun i => (p i).1) ha
  have hb := h.right.sub_anti (t := r.map Prod.snd) (by simpa) (fun i => (q i).1) hb
  rw [List.map_id]
  exact eq r a ha b hb (by simpa using h.sub r n a ha b hb)

variable (Φ : Sys R (G × Γ) (I × J) A) (Ψ : Sys R Γ J B) (Θ : Sys R (G × Γ) (I × J) C) (μ : B → A →ₗ[R] C) (act : Γ → J → J) (V : List J → List J)
  (e : ℤ) (F E : List J → Φ.cover.Ch)

def OfFibre : Prop := (∀ γ i j, ((Φ.act (γ, 1) i).1, j) = Φ.act (γ, 1) (i.1, j)) ∧
  ∀ s t : List (I × J), t.map Prod.fst ⊆ s.map Prod.fst → Φ.sub s ≤ Φ.sub t ∧ Φ.null s ≤ Φ.null t

structure Near : Prop where
  big : Φ.IsUnitLift act V e F
  lift : Φ.IsUnitLift act id e E
  htpy : ∃ H, Φ.IsUnitLoc act V (e + 1) H ∧ ∀ s, F s = E s + d (H s) + cob H s

def real : Ψ.Ch →ₗ[R] Θ.Ch := Ψ.desc fun s b => Φ.cover.map Θ id (μ b) (F s)

variable {Φ Ψ Θ μ act V e F E}

theorem Near.vertex (h : Φ.Near act V e F E) (j) : Bounds (Φ.car (V [j])) e (F [j] - E [j]) :=
  let ⟨H, l, k⟩ := h.htpy; ⟨H [j], l.mem _, by simpa using l.deg [j], by simp [k, cob_cons, l.nil]⟩

theorem _root_.ArtinAllFields.Ch.Fib.Valid.ofFibre {𝔉 : Fib G I} (v : 𝔉.Valid) (w : Ψ.Valid) (ρ : Representation R (G × Γ) A) (S) : (𝔉.tot Ψ.act ρ S).OfFibre := by
  refine ⟨by simp [Fib.tot, w.act_one], fun s t l => ⟨?_, ?_⟩⟩
  · by_cases h : 𝔉.ok (s.map Prod.fst) <;> simp [Fib.tot, h, v.admissibleAnti₂ l]
  · by_cases h : 𝔉.bd (s.map Prod.fst) <;> simp [Fib.tot, h, v.bd_anti l]

theorem OfFibre.shrink (h : Φ.OfFibre) (v : Φ.Valid) {s t : List J} (ne : s ≠ []) (le : s ⊆ t) {y n} (m : y ∈ Φ.car t) (deg : y ∈ DifferentialGrading.X n)
    (b : d y ∈ Φ.car s) : ∃ z ∈ Φ.car t, z ∈ DifferentialGrading.X (n + 1) ∧ y - d z ∈ Φ.car s := by
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil s ne
  have w := valid_cover v
  let r (i : I × J) := (i.1, j)
  have co : Φ.cover.IsCo fun u a => prism r id (Φ.cover.of · a) u := .of_comb w (fun _ => rfl) fun u _ γ c a b x k =>
    CapAux.prism_comb r id _ (Φ.cover.act γ) (fun i => h.1 γ i j) (fun _ => rfl) c (u.map r ++ u) u
      (fun i m => ⟨List.mem_append_left _ (List.mem_map_of_mem m), List.mem_append_right _ m⟩) fun _ l =>
        Φ.cover.isCo_of.comb w (k.of_le (h.2 _ _ (by simp [r, Function.comp_def]))) l
  obtain ⟨P, hP⟩ : ∃ P, P = Φ.cover.desc fun u a => prism r id (Φ.cover.of · a) u := ⟨_, rfl⟩
  have into {s} (hj : j ∈ s) : Φ.car s ≤ (Φ.car s).comap P := Submodule.span_le.2 (by
    rintro _ ⟨u, a, o, rfl⟩
    obtain ha | ha := em' (a ∈ Φ.cover.sub u)
    · simp [of_eq_zero (.inr (.inl ha))]
    rw [SetLike.mem_coe, Submodule.mem_comap, hP, co.desc_of ha]
    exact prism_mem fun t k _ => Submodule.subset_span ⟨t, a, fun i m => by obtain ⟨x, m, rfl | rfl⟩ := k i m; exacts [hj, o _ m], rfl⟩)
  have k (y) : y - d (P y) - P (d y) ∈ Φ.car s := by
    induction y using Ch.ind with
    | add x y a b => convert add_mem a b using 1; simp only [map_add]; abel
    | of u a ha =>
      have : prism r id (fun t => d (Φ.cover.of t a) - cob (Φ.cover.of · a) t) u = 0 := prism_mem (S := (⊥ : AddSubgroup Φ.cover.Ch)) fun t k _ =>
        sub_eq_zero.2 (w.d_of ((h.2 u t (List.forall_mem_map.2 fun i m => by
          obtain ⟨x, m, e | e⟩ := k i m <;> exact List.mem_map.2 ⟨x, m, e ▸ rfl⟩)).1 ha))
      rw [prism_sub, sub_eq_zero] at this
      rw [hP, co.desc_d w ha, co.desc_of ha, map_prism, this, cob_prism, List.map_id]
      exact Submodule.subset_span ⟨u.map r, a, List.forall_mem_map.2 fun _ _ => hj, by abel⟩
  refine ⟨P y, into (le hj) m, mem_of_deg P (fun u a ha l => ?_) deg, (Submodule.sub_mem_iff_left (Φ.car s) (into hj b)).1 (k y)⟩
  rw [hP, co.desc_of ha]
  exact prism_mem fun t _ k => Sys.of_mem (by omega)

open Cone in
theorem IsUnitLift.exists_near (l : Φ.IsUnitLift Ψ.act V e F) (h : Φ.OfFibre) (v : Φ.Valid) (w : Ψ.Valid) (snd : ∀ γ i, (Φ.act γ i).2 = Ψ.act γ.2 i.2)
    (le : ∀ s, s ⊆ V s) (mono : ∀ ⦃t s⦄, t ⊆ s → V t ⊆ V s) (eqv : ∀ γ s, ∀ j ∈ V s, Ψ.act γ j ∈ V (s.map (Ψ.act γ))) : ∃ E, Φ.Near Ψ.act V e F E := by
  have dg := (valid_cover v).isDifferentialGraded₂
  obtain ⟨τ, k⟩ := v.exists_deck (.inl G Γ) (.snd G Γ) (Prod.mk_left_injective 1) (by ext; simp [Prod.ext_iff, Subgroup.mem_prod, eq_comm]) Prod.snd_surjective
  have hτ (γ) : τ γ = Φ.deck _ (1, γ) := (k (1, γ)).1
  have hom (γ) : IsHom 0 (τ γ) := (k (1, γ)).2.1
  have mv (γ) {s t : List J} (k : ∀ j ∈ s, Ψ.act γ j ∈ t) : Φ.car s ≤ (Φ.car t).comap (τ γ) := Submodule.span_le.2 (by
    rintro _ ⟨u, a, o, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hτ, Cross.deck_of v]
    exact Submodule.subset_span ⟨_, _, List.forall_mem_map.2 fun i m => by simpa [snd] using k _ (o i m), rfl⟩)
  let Ψ₀ : Sys R Γ J R := ⟨Ψ.act, fun _ x => x, fun _ => ⊤, fun _ => ⊥⟩
  let K (s) := (Φ.car s).prod (Φ.car (V s))
  have ex (s) (ne : s ≠ []) (n x) (m : x ∈ K s) (deg : x ∈ DifferentialGrading.X n) (c : d x = 0) : Bounds (K s) n x := by
    have c : d x.2 = -x.1 := eq_neg_of_add_eq_zero_right (congrArg Prod.snd c)
    obtain ⟨z, a, b, k⟩ := h.shrink v ne (le s) m.2 deg.2 (c ▸ Submodule.neg_mem _ m.1)
    exact ⟨(x.2 - d z, z), ⟨k, a⟩, ⟨AddSubgroup.sub_mem _ (by simpa using deg.2) (dg.d_mem b), b⟩, by simp [d_eq, c, dg.dd]⟩
  have c : Ψ₀.IsCarrier (τ.prod τ) K e :=
    ⟨⟨w.act_one, w.act_mul, w.free, fun _ => LinearMap.id.isLinear, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl,
      fun _ _ _ => id, fun _ _ _ => id⟩, fun _ _ => .of_equiv Submodule.topEquiv.symm, Cone.isDifferentialGraded_prod dg,
      fun γ => ⟨fun n x m => ⟨by simpa using (hom γ).deg m.1, (hom γ).deg m.2⟩, by simp [d_eq, (hom γ).comm]⟩,
      fun _ _ _ u => Submodule.prod_mono (carrier_mono u) (carrier_mono (mono u)),
      fun γ s x m => ⟨mv γ (fun _ => List.mem_map_of_mem) m.1, mv γ (eqv γ s) m.2⟩, fun s ne _ n _ => ex s ne n⟩
  have L : Ψ₀.IsLift (τ.prod τ) K e fun s r => LinearMap.inr R Φ.cover.Ch _ (r • F s) :=
    ⟨⟨by simp [l.nil], fun _ => ⟨by simp [add_smul], by simp [mul_smul]⟩, fun s r _ => ⟨AddSubgroup.zero_mem _, dg.smul_mem r (l.deg s)⟩,
      fun s r _ => ⟨Submodule.zero_mem _, Submodule.smul_mem _ r (l.mem s)⟩, by simp [Ψ₀, l.eqv, hτ]⟩, fun s r _ => by
        rw [← map_cob, cob_smul]; simp [d_eq, l.closed]⟩
  obtain ⟨H, loc, k⟩ := c.exists_null L fun i a m => ex _ (by simp) _ _ (L.mem _ a m) (by simpa using L.deg [i] a m)
    (by simp [d_eq, l.closed, cob_cons, l.nil])
  have q (γ s) := Prod.ext_iff.1 (loc.eqv γ s 1 trivial)
  refine ⟨fun s => (H s 1).1, l, ⟨⟨by simp [loc.nil], fun s => ?_, fun s => (loc.mem s 1 trivial).1, fun γ s => hτ γ ▸ (q γ s).1⟩, fun s => ?_⟩,
    fun s => (H s 1).2, ⟨by simp [loc.nil], fun s => (loc.deg s 1 trivial).2, fun s => (loc.mem s 1 trivial).2, fun γ s => hτ γ ▸ (q γ s).2⟩, fun s => ?_⟩
  · simpa [← add_assoc] using (loc.deg s 1 trivial).1
  · have := congrArg (AddMonoidHom.fst _ _) (k s 1 trivial)
    rw [map_add, map_cob] at this
    exact neg_add_eq_zero.1 this.symm
  · have := congrArg (AddMonoidHom.snd _ _) (k s 1 trivial)
    rwa [map_add, map_cob, one_smul] at this

namespace IsPairing
variable (h : IsPairing Φ Ψ Θ μ) (cst : ∀ s t, Ψ.sub s ≤ Ψ.sub t) {s : List J} {b : B}
include h cst

theorem isMap_const (hb : b ∈ Ψ.sub s) : Φ.cover.IsMap Θ (·, 1) id (μ b) where
  act γ i := congr($(h.same) (γ, 1) i)
  lin _ _ := ⟨by simp, by simp⟩
  eqv γ r n a m := by simpa [h.base.ρ_one] using h.eqv (γ, 1) (r.map Prod.snd) (by simpa) b (cst _ _ hb) r a m
  sub r n a m := by simpa using h.sub (cst _ (r.map Prod.snd) hb) n (fun _ => List.mem_map_of_mem) m
  null r n a m z := by simpa using h.null (cst _ (r.map Prod.snd) hb) n (fun _ => List.mem_map_of_mem) m (.inl z)

theorem pairAt_eq (hb : b ∈ Ψ.sub s) {t x} (m : x ∈ Φ.car t) : Φ.cover.map Θ id (μ b) x = pairAt Φ Θ μ t b x :=
  linearMap_eq_of_mem_car _ _ m fun r a _ _ o ha => by rw [h.ev_of (cst _ _ hb) o ha, (h.isMap_const cst hb).map_of ha, List.map_id]

theorem isCo_real (nl : ∀ s, Ψ.null s ≤ Ψ.null (V s)) (l : Φ.IsUnitLoc Ψ.act V e F) : Ψ.IsCo fun s b => Φ.cover.map Θ id (μ b) (F s) where
  nil := by simp [l.nil]
  lin s := .of_comb fun r a ha b hb => by
    rw [h.pairAt_eq cst ha (l.mem s), h.pairAt_eq cst hb (l.mem s), h.pairAt_eq cst (add_mem (Submodule.smul_mem _ r ha) hb) (l.mem s)]
    exact (h.ev_lin (l.mem s)).comb r (cst _ _ ha) (cst _ _ hb)
  null s b hb z := linearMap_eq_of_mem_car _ 0 (l.mem s) fun r a _ n o ha => by
    rw [(h.isMap_const cst hb).map_of ha, List.map_id]
    exact of_null (h.null (cst _ _ hb) n o ha (.inr (nl s z)))
  inv γ s b hb hb' := by
    rw [l.eqv, ← LinearMap.comp_apply]
    refine linearMap_eq_of_mem_car _ _ (l.mem s) fun r a _ n o ha => ?_
    rw [LinearMap.comp_apply, Cross.deck_of h.scalar, (h.isMap_const cst hb).map_of ha, (h.isMap_const cst hb').map_of (h.scalar.sub_act _ _ _ ha),
      List.map_id, List.map_id]
    exact h.of_act (cst _ _ hb) n o ha (1, γ)

theorem pairing_eq (l : Φ.IsUnitLoc Ψ.act id e F) : pairing Φ Ψ Θ μ F = real Φ Ψ Θ μ F := by
  have k (s b) (hb : b ∈ Ψ.sub s) : real Φ Ψ Θ μ F (Ψ.of s b) = pairAt Φ Θ μ s b (F s) :=
    ((h.isCo_real cst (fun _ => le_rfl) l).desc_of hb).trans (h.pairAt_eq cst hb (l.mem s))
  have ex : ∃ f : Ψ.Ch →ₗ[R] Θ.Ch, ∀ s, ∀ b ∈ Ψ.sub s, f (Ψ.of s b) = pairAt Φ Θ μ s b (F s) := ⟨_, k⟩
  rw [pairing, desc, dif_pos ex]
  exact hom_ext fun s _ b hb => (ex.choose_spec s b hb).trans (k s b hb).symm

theorem isHom_real (l : Φ.IsUnitLift Ψ.act id e F) : IsHom e (real Φ Ψ Θ μ F) :=
  have k {s b} (hb : b ∈ Ψ.sub s) := (h.isMap_const cst hb).isHom (valid_cover h.scalar) h.valid
  (h.isCo_real cst (fun _ => le_rfl) l.1).isHom h.base (fun s b hb => by simpa using (k hb).deg (l.deg s))
    fun s _ b hb => by rw [(k hb).comm, l.closed, map_cob]

theorem htpy_near (nl : ∀ s, Ψ.null s ≤ Ψ.null (V s)) (n : Φ.Near Ψ.act V e F E) : Htpy R e (real Φ Ψ Θ μ F) (real Φ Ψ Θ μ E) := by
  have k {s b} (hb : b ∈ Ψ.sub s) := (h.isMap_const cst hb).isHom (valid_cover h.scalar) h.valid
  obtain ⟨H, l, eq⟩ := n.htpy
  have co := h.isCo_real cst nl l
  refine htpy_of_gen (real Φ Ψ Θ μ H) (fun s b hb => ?_) (fun s _ b hb => ?_) <;> unfold real <;> rw [co.desc_of hb]
  · simpa using (k hb).deg (l.deg s)
  · rw [co.desc_d h.base hb, (h.isCo_real cst nl n.big.1).desc_of hb, (h.isCo_real cst (fun _ => le_rfl) n.lift.1).desc_of hb, eq,
      map_add, map_add, map_cob, (k hb).comm]
    abel

end IsPairing

variable {Φ' : Sys R (G' × Γ') (I' × J') A'} {Ψ' : Sys R Γ' J' B'} {Θ' : Sys R (G' × Γ') (I' × J') C'} {μ' : B' → A' →ₗ[R] C'}
  {Φ₂ : Sys R ((G × G') × Γ × Γ') ((I × I') × J × J') A₂} {Ψ₂ : Sys R (Γ × Γ') (J × J') B₂} {Θ₂ : Sys R ((G × G') × Γ × Γ') ((I × I') × J × J') C₂}
  {μ₂ : B₂ → A₂ →ₗ[R] C₂} {α : A →ₗ[R] A' →ₗ[R] A₂} {β : B →ₗ[R] B' →ₗ[R] B₂} {γ : C →ₗ[R] C' →ₗ[R] C₂} {e' : ℤ} {F' : List J' → Φ'.cover.Ch}
  (a : IsCross Φ Φ' Φ₂ mid mid α) (b : IsCross Ψ Ψ' Ψ₂ id id β) (l : Φ.IsUnitLift Ψ.act id e F) (l' : Φ'.IsUnitLift Ψ'.act id e' F') (ev : Even e)
include b l l' ev

theorem IsCross.exists_lift (h : Φ₂.OfFibre) (snd : ∀ γ i, (Φ₂.act γ i).2 = Ψ₂.act γ.2 i.2) : ∃ E, Φ₂.Near Ψ₂.act rect (e + e') (a.lift F F') E := by
  have k : Ψ₂.act = fun γ => Prod.map (Ψ.act γ.1) (Ψ'.act γ.2) := (funext₂ b.act).symm
  refine IsUnitLift.exists_near (k ▸ a.isUnitLift l l' ev) h a.valid b.valid snd (fun s j m => mem_rect.2 ⟨List.mem_map_of_mem m, List.mem_map_of_mem m⟩)
    (fun t s u j m => mem_rect.2 ((mem_rect.1 m).imp (List.map_subset _ u ·) (List.map_subset _ u ·))) fun γ s j m => ?_
  simp only [mem_rect, List.map_map, List.mem_map, k] at m ⊢
  exact m.imp (.imp fun _ => .imp_right (congrArg (Ψ.act γ.1))) (.imp fun _ => .imp_right (congrArg (Ψ'.act γ.2)))

theorem IsCross.htpy_real (c : IsCross Θ Θ' Θ₂ mid mid γ) (p : IsPairing Φ Ψ Θ μ) (p' : IsPairing Φ' Ψ' Θ' μ') (p₂ : IsPairing Φ₂ Ψ₂ Θ₂ μ₂)
    (k : ∀ s t, Ψ.sub s ≤ Ψ.sub t) (k' : ∀ s t, Ψ'.sub s ≤ Ψ'.sub t) (k₂ : ∀ s t, Ψ₂.sub s ≤ Ψ₂.sub t) (nl : ∀ s, Ψ₂.null s ≤ Ψ₂.null (rect s))
    (co : ∀ f ∈ Ψ.sub [], ∀ f' ∈ Ψ'.sub [], ∀ x x', μ₂ (β f f') (α x x') = γ (μ f x) (μ' f' x')) {E} (n : Φ₂.Near Ψ₂.act rect (e + e') (a.lift F F') E) :
    Htpy R (e + e') (real Φ₂ Ψ₂ Θ₂ μ₂ E ∘ b.map) (c.map ∘ₗ TensorProduct.map (real Φ Ψ Θ μ F) (real Φ' Ψ' Θ' μ' F')) := by
  refine (((p₂.htpy_near k₂ nl n).symm.right b.isHom).cast (zero_add _)).trans (b.homotopy_of_alexanderWhitney _ _ ?_ fun r f m f' m' m₂ => ?_)
  · exact (c.isHom.comp (isHom_map b.left.isDifferentialGraded₂ b.right.isDifferentialGraded₂ c.left.isDifferentialGraded₂ c.right.isDifferentialGraded₂ (p.isHom_real k l) (p'.isHom_real k' l') ev)).cast (add_zero _)
  unfold real
  rw [(p₂.isCo_real k₂ nl n.big.1).desc_of m₂, IsCross.lift, map_alexanderWhitney]
  refine congrArg (AlexanderWhitney · r) (funext₂ fun t u => ?_)
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, (p.isCo_real k (fun _ => le_rfl) l.1).desc_of (k _ _ m),
    (p'.isCo_real k' (fun _ => le_rfl) l'.1).desc_of (k' _ _ m')]
  exact a.cover.map_map c (p.isMap_const k m) (p'.isMap_const k' m') (p₂.isMap_const k₂ m₂) (fun _ => rfl) (co f (k _ _ m) f' (k' _ _ m')) _ _

end ArtinAllFields.Ch.Sys
