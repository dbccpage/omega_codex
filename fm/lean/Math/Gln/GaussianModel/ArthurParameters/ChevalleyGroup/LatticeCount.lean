import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.AffineTitsSystem

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
variable {Δ L : Type} [CommRing Δ] [CommRing L] [Algebra Δ L] (ν : ι → ℤ) (D : Disc Δ L)

variable (C) in
theorem _root_.ArthurParameters.Cartan.sum_pos_roots : ∑ α : C.Root with α.Pos, α.wt = 2 := by
  ext i
  have : ∑ α ∈ ({α | α.Pos} : Finset C.Root).erase (C.simple i), α.wt i = 0 := by
    have e (α : C.Root) : (C.s i • α).wt i = -α.wt i := by simp [Root.refl_wt]; ring
    refine Finset.sum_involution (fun α _ => C.s i • α) (fun α _ => by rw [e]; simp) (fun α _ ne f => by have := e α; rw [f] at this; omega)
      (fun α m => ?_) (by simp)
    simp at m ⊢
    exact ⟨fun f => by simpa [show α = -C.simple i by simpa using congr(C.s i • $f)] using m.2, m.2.smul m.1⟩
  rw [Finset.sum_apply, ← Finset.add_sum_erase _ _ (a := C.simple i) (by simp), this]; simp

theorem card_U_inf (F : Gauge ι R) : Nat.card (G.U R ν ⊓ G.group F :) = ∏ α : C.Root with 0 < α.wt ⬝ᵥ ν, Nat.card (F α.wt) := by
  rw [Finset.prod_subtype (p := fun α : C.Root => 0 < α.wt ⬝ᵥ ν) _ (by simp), ← Nat.card_pi]
  have pos (α) := (C.mem_roots ν α).1
  have nd := C.nodup_roots ν
  refine (Nat.card_eq_of_bijective (fun c => ⟨G.prod (C.roots ν) fun α => if h : 0 < α.wt ⬝ᵥ ν then (c ⟨α, h⟩).1 else 0, G.prod_mem_U ν pos _,
    (G.prod_mem_group ν nd pos).2 fun α m => by simp [pos α m]⟩) ⟨fun c d e => funext fun α => ?_, fun ⟨g, m⟩ => ?_⟩).symm
  · simpa [α.2] using G.prod_inj ν nd pos congr(($e).1) α (by simp [α.2])
  · obtain ⟨c, rfl⟩ := G.exists_prod ν nd (C.mem_roots ν) m.1
    exact ⟨fun α => ⟨c α, (G.prod_mem_group ν nd pos).1 m.2 α (by simp [α.2])⟩, Subtype.ext (G.prod_congr (by simp +contextual))⟩

theorem relIndex_U [Finite R] (F : Gauge ι R) : (G.group F).relIndex (G.U R ν) = ∏ α : C.Root with 0 < α.wt ⬝ᵥ ν, (F α.wt).index := by
  have p := G.card_U_inf ν (R := R) ⟨fun _ => ⊤, by simp⟩
  rw [inf_eq_left.2 (by exact G.group_mono fun _ => le_top)] at p
  have q := Subgroup.relIndex_mul_relIndex ⊥ (G.U R ν ⊓ G.group F) _ bot_le inf_le_left
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, Subgroup.inf_relIndex_left, p] at q
  refine mul_left_cancel₀ Nat.card_pos.ne' (q.trans ?_)
  rw [card_U_inf, ← Finset.prod_mul_distrib]; simp

theorem Disc.card_quotient (k : ℕ) : Nat.card (Δ ⧸ Ideal.span {D.t ^ k}) = Nat.card (Δ ⧸ Ideal.span {D.t}) ^ k := by
  induction k with
  | zero => rw [pow_zero, Ideal.span_singleton_one]; exact Nat.card_unique
  | succ k ih =>
    refine (AddSubgroup.relIndex_mul_index (H := (Ideal.span {D.t ^ (k + 1)}).toAddSubgroup) (K := (Ideal.span {D.t ^ k}).toAddSubgroup)
      (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ k.le_succ))).symm.trans (.trans (congrArg₂ (· * ·) ?_ ih) (pow_succ' _ _).symm)
    rw [show (Ideal.span {D.t ^ k}).toAddSubgroup = (AddMonoidHom.mulRight (D.t ^ k)).range by ext; exact Ideal.mem_span_singleton', ← AddSubgroup.index_comap]
    refine congrArg AddSubgroup.index (AddSubgroup.ext fun c => Ideal.mem_span_singleton.trans (.trans (exists_congr fun d => ?_) Ideal.mem_span_singleton.symm))
    simp [← D.injective.eq_iff, D.map_t, pow_succ, mul_comm (algebraMap Δ L c), mul_assoc, (D.τ.isUnit.pow k).mul_right_inj]

variable [Finite (Δ ⧸ Ideal.span {D.t})]

instance (k : ℕ) : Finite (Δ ⧸ Ideal.span {D.t ^ k}) := Nat.finite_of_card_ne_zero (D.card_quotient k ▸ pow_ne_zero _ Nat.card_pos.ne')

omit [Finite (Δ ⧸ Ideal.span {D.t})] in
theorem conj_cochar_mem {g} : (G.cochar ν D.τ)⁻¹ * g * G.cochar ν D.τ ∈ G.hyper D ↔ g ∈ G.group (D.gauge (· ⬝ᵥ ν) (by simp)) := by
  have c := G.points_le_scheme (G.cochar_mem ν D.τ)
  refine and_congr ((mul_mem_cancel_right c).trans (mul_mem_cancel_left (inv_mem c))) (forall₂_congr fun a b => ?_)
  have : (((G.cochar ν D.τ)⁻¹ * g * G.cochar ν D.τ).1 - (1 : Matrix n n L)) a b = (D.τ ^ ((G.wt a - G.wt b) ⬝ᵥ ν))⁻¹.1 * (g.1 - 1) a b := by
    have := conj_sub_one (G.cochar ν D.τ)⁻¹ g
    rw [inv_inv] at this
    rw [this, ← cochar_neg, coe_cochar, coe_cochar, mul_diagonal, diagonal_mul]; simp [_root_.zpow_sub]; ring
  simp only [this, Disc.gauge, D.mem_pow, zpow_zero, Units.val_one, one_mul, Units.eq_inv_mul_iff_mul_eq]

theorem ncard_orbit {Γ : Type} [Group Γ] (H K : Subgroup Γ) (g : Γ) :
    ((fun u => (↑(u * g) : Γ ⧸ K)) '' H).ncard = (K.comap (MulAut.conj g⁻¹).toMonoidHom).relIndex H := by
  convert (MulAction.index_stabilizer H (g : Γ ⧸ K)).symm
  · exact Set.image_eq_range _ _
  · refine congrArg Subgroup.index (Subgroup.ext fun u => .trans ?_ (QuotientGroup.eq.symm.trans eq_comm))
    simp [Subgroup.mem_subgroupOf, mul_assoc]

theorem finite_orbit [D.IsField] {g} (m : g ∈ G.scheme L) : ((fun k => (↑(k * g) : GL n L ⧸ G.hyper D)) '' G.hyper D).Finite := by
  have bound (X : Matrix n n L) : ∃ k : ℕ, ∀ a b, X a b ∈ D.pow (-k) := by
    choose j h using D.exists_mem_pow
    obtain ⟨k, l⟩ := Finite.exists_le fun p : n × n => (j (X p.1 p.2)).natAbs
    exact ⟨k, fun a b => D.pow_anti (by have := l (a, b); dsimp only at this; omega) (h _)⟩
  obtain ⟨⟨j, p⟩, k, q⟩ := And.intro (bound g⁻¹.1) (bound g.1)
  refine Set.finite_of_ncard_ne_zero ?_
  rw [ncard_orbit]
  nth_rw 2 [hyper_eq]
  rw [← Subgroup.relIndex_comap]
  refine (Subgroup.finiteIndex_of_le (H := ((GeneralLinearGroup.map (Ideal.Quotient.mk (.span {D.t ^ (j + k)}))).comp (G.scheme Δ).subtype).ker) fun u e => ?_).1
  refine ⟨mul_mem (mul_mem (inv_mem m) (G.map_mem_scheme _ u.2)) m, ?_⟩
  change G.Fits _ ((g⁻¹ * GeneralLinearGroup.map (algebraMap Δ L) u.1 * g⁻¹⁻¹ : GL n L).1 - 1)
  rw [conj_sub_one]
  refine fun a b => sum_mem fun c _ => D.mul_mem (j := k) (sum_mem fun d _ => D.mul_mem (k := (j + k : ℕ)) (p a d) ?_) (q c b) (by simp)
  have : D.t ^ (j + k) ∣ (u.1.1 - 1) d c := by
    simpa [← Ideal.Quotient.eq_zero_iff_dvd, sub_eq_zero, one_apply] using congr($(MonoidHom.mem_ker.1 e) d c)
  simpa [one_apply] using (D.map_mem_iff _).2 this

theorem card_orbit (d : C.IsDominant ν) :
    ((fun u => (↑(u * G.cochar ν D.τ) : GL n L ⧸ G.hyper D)) '' (G.U L C.reg ⊓ G.hyper D : Subgroup _)).ncard =
      Nat.card (Δ ⧸ Ideal.span {D.t}) ^ (2 * ∑ i, ν i).toNat := by
  obtain ⟨k, l⟩ := Finite.exists_le (Sum.elim (fun α : C.Root => (α.wt ⬝ᵥ ν).toNat) fun p : n × n => ((G.wt p.1 - G.wt p.2) ⬝ᵥ ν).toNat)
  let π := Ideal.Quotient.mk (.span {D.t ^ k})
  let F : Gauge ι (Δ ⧸ Ideal.span {D.t ^ k}) := ⟨fun μ => (Ideal.span {π D.t ^ (μ ⬝ᵥ ν).toNat}).toAddSubgroup, fun p q =>
    Ideal.mem_span_singleton.2 (.trans (by rw [← pow_add, add_dotProduct]; exact pow_dvd_pow _ (by omega))
      (mul_dvd_mul (Ideal.mem_span_singleton.1 p) (Ideal.mem_span_singleton.1 q)))⟩
  have mem {μ} (l : (μ ⬝ᵥ ν).toNat ≤ k) (c) : π c ∈ F μ ↔ c ∈ Ideal.span {D.t ^ (μ ⬝ᵥ ν).toNat} := by
    rw [← Ideal.mem_quotient_iff_mem (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow D.t l)), Ideal.map_span]; simp [F, π]
  have e₁ : G.U L C.reg ⊓ G.hyper D = (G.U Δ C.reg).map (GeneralLinearGroup.map (algebraMap Δ L)) := by
    refine le_antisymm (G.U_inf_le _ fun α p c m => ?_) (Subgroup.map_le_iff_le_comap.2 fun u m => ⟨G.map_mem_U _ _ m, (G.hyper_eq D).ge ⟨u, m.1, rfl⟩⟩)
    obtain ⟨c, rfl⟩ := D.mem_pow.1 m
    exact ⟨_, G.x_mem_U α _ p c, by simp [map_x]⟩
  have e₂ : G.U _ C.reg = (G.U Δ C.reg).map (GeneralLinearGroup.map π) :=
    le_antisymm (G.U_le _ fun α p => Ideal.Quotient.mk_surjective.forall.2 fun c => ⟨_, G.x_mem_U α _ p c, G.map_x _ _ _⟩)
      (Subgroup.map_le_iff_le_comap.2 fun _ => G.map_mem_U _ _)
  convert G.relIndex_U C.reg F using 1
  · rw [ncard_orbit, e₁, e₂, ← Subgroup.relIndex_comap, ← Subgroup.relIndex_comap]
    refine congrArg Subgroup.index (Subgroup.ext fun u => (G.conj_cochar_mem ν D).trans <|
      and_congr (iff_of_true (G.map_mem_scheme _ u.2.1) (G.map_mem_scheme _ u.2.1)) (forall₂_congr fun a b => ?_))
    have e {S : Type} [CommRing S] (f : Δ →+* S) (g : GL n Δ) : ((GeneralLinearGroup.map f g).1 - 1) a b = f ((g.1 - 1) a b) := by simp [one_apply]
    rw [e, e, mem (l (.inr (a, b))), Ideal.mem_span_singleton, ← D.map_mem_iff]
    refine ⟨fun m => ?_, (D.pow_anti (Int.self_le_toNat _) ·)⟩
    obtain p | p := le_total 0 ((G.wt a - G.wt b) ⬝ᵥ ν)
    exacts [D.pow_anti (Int.toNat_of_nonneg p).le m, D.pow_anti (by rw [Int.toNat_of_nonpos p]; rfl) (D.map_mem _)]
  · have (α : C.Root) : (F α.wt).index = Nat.card (Δ ⧸ Ideal.span {D.t}) ^ (α.wt ⬝ᵥ ν).toNat := by
      rw [← D.card_quotient, ← AddSubgroup.index_comap_of_surjective _ (f := π.toAddMonoidHom) Ideal.Quotient.mk_surjective]
      exact congrArg AddSubgroup.index (AddSubgroup.ext (mem (l (.inl α))))
    simp only [this, Finset.prod_pow_eq_pow_sum]
    rw [show 2 * ∑ i, ν i = 2 ⬝ᵥ ν from Finset.mul_sum _ _ _, ← C.sum_pos_roots, sum_dotProduct, ← Int.toNat_natCast (∑ α with _, _), Nat.cast_sum]
    congr 2
    exact Finset.sum_congr rfl fun α m => (Int.toNat_of_nonneg (d.nonneg (Root.Pos.mem_cone (Finset.mem_filter.1 m).2))).symm

end ArthurParameters.Chevalley
