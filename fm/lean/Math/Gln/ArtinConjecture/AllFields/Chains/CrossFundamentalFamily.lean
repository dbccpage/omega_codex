import Gln.ArtinConjecture.AllFields.Chains.CrossProductLift
import Gln.ArtinConjecture.AllFields.Chains.ScalarSystem
noncomputable section
open scoped Classical TensorProduct
open Function
namespace ArtinAllFields.Ch.CrossFund
open Fn Shuffle
open Sys (IsCross)
variable {R G G' Γ Γ' I I' J J' 𝒜 𝒜' A B C E Y Y' : Type} [CommRing R] [Group G] [Group G'] [Group Γ] [Group Γ'] [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup E] [Module R E] {𝔉 : Fib G I} {𝔊 : Fib G' I'} {n n' D D' : ℕ}

def sh (r : List (I × I')) (t : List I × List I') : ℤ := ez (fun u => if u = r then 1 else 0) t.1 t.2

def cr (c : List I → ℤ) (c' : List I' → ℤ) (r : List (I × I')) : ℤ := ∑ᶠ t : List I × List I', c t.1 * c' t.2 * sh r t

theorem hasSum_gen [TopologicalSpace A] [DecidableEq I] (v : 𝔉.Valid) (ρ : Representation R G A) {s} (c : Cell 𝔉 s) (a t) :
    HasSum (fun γ => (if s.map (𝔉.act γ) = t then (1 : ℤ) else 0) • ρ γ a) (gen 𝔉 ρ s a t) := by
  by_cases h : ∃ γ, s.map (𝔉.act γ) = t
  · obtain ⟨γ, rfl⟩ := h
    rw [gen_mv v, if_pos c]
    refine (hasSum_ite_eq γ _).congr_fun fun δ => ?_
    simp only [(mv_free v c.1).eq_iff]; split_ifs with e <;> simp [e]
  · simp [gen_off h, not_exists.1 h]

section
variable (v : 𝔉.Valid) (w : 𝔊.Valid) (e : Γ ≃* G × G') {ρ : Representation R G A} {ρ' : Representation R G' B} {ρ₂ : Representation R Γ C} {S : Submodule R A}
  {S' : Submodule R B} {S₂ : Submodule R C} {μ : A →ₗ[R] B →ₗ[R] C}
include v w

theorem co_map [TopologicalSpace C] [IsTopologicalAddGroup C]
    (h : IsCross (𝔉.sys (fun γ => ρ γ) S) (𝔊.sys (fun γ => ρ' γ) S') (((𝔉.prod 𝔊).res e).sys (fun γ => ρ₂ γ) S₂) e.symm id μ) (x y r) :
    HasSum (fun t => sh r t • μ (co 𝔉 ρ S x t.1) (co 𝔊 ρ' S' y t.2)) (co _ ρ₂ S₂ (h.map (x ⊗ₜ y)) r) := by
  have V := (Cut.Twist.prod v w e).valid
  induction x using Sys.Ch.ind with
  | add _ _ a b => simpa [TensorProduct.add_tmul] using a.add b
  | of s x i => ?_
  induction y using Sys.Ch.ind with
  | add _ _ a b => simpa [TensorProduct.tmul_add] using a.add b
  | of t y j => ?_
  by_cases a : Cell 𝔉 s; swap
  · rw [Sys.of_eq_zero (s := s) (a := x) (by rw [mem_sub, mem_null]; unfold Cell at a; clear * - a; tauto)]; simp
  by_cases b : Cell 𝔊 t; swap
  · rw [Sys.of_eq_zero (s := t) (a := y) (by rw [mem_sub, mem_null]; unfold Cell at b; clear * - b; tauto)]; simp
  have k : HasSum (fun γ => sh r (s.map (𝔉.act (e γ).1), t.map (𝔊.act (e γ).2)) • ρ₂ γ (μ x y)) (co _ ρ₂ S₂ (h.map (Sys.of _ s x ⊗ₜ Sys.of _ t y)) r) := by
    rw [h.map_of i j, map_eilenbergZilber₂, h.congr fun r k => co_of V (k i j).1]
    obtain ⟨z, z1, z2⟩ := exists_finsupp_eilenbergZilber_eq_sum s t
    simp only [sh, ez_list_map_map, z2, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, smul_assoc, List.map_id]
    refine hasSum_sum fun u m => HasSum.const_smul _ ?_
    obtain ⟨n, -, p, q⟩ := z1 u m
    exact hasSum_gen V ρ₂ (s := u) ⟨n, ⟨v.admissibleAnti₂ (fun i => (p i).1) a.2.1, w.admissibleAnti₂ (fun i => (q i).1) b.2.1⟩,
      not_or.2 ⟨mt (v.bd_anti fun i => (p i).2) a.2.2, mt (w.bd_anti fun i => (q i).2) b.2.2⟩⟩ _ r
  rw [co_of v i, co_of w j]
  refine ((((mv_free v a.1).prodMap (mv_free w b.1)).comp e.injective).hasSum_iff fun u m => ?_).1 (k.congr_fun fun γ => congrArg (sh r _ • ·) ?_)
  · by_cases p : ∃ γ, s.map (𝔉.act γ) = u.1; swap; simp [gen_off p]
    obtain ⟨γ, p⟩ := p
    rw [gen_off (s := t) fun ⟨δ, q⟩ => m ⟨e.symm (γ, δ), by simp [p, q]⟩]; simp
  · simpa [gen_mv v, gen_mv w, a, b] using h.eqv (e γ) x y

variable (st : ∀ γ, ∀ a ∈ S, ρ γ a ∈ S) (st' : ∀ γ, ∀ a ∈ S', ρ' γ a ∈ S') (st₂ : ∀ γ, ∀ a ∈ S₂, ρ₂ γ a ∈ S₂) (μ)
  (eqv : ∀ (γ : G × G') a b, μ (ρ γ.1 a) (ρ' γ.2 b) = ρ₂ (e.symm γ) (μ a b)) (mem : ∀ a ∈ S, ∀ b ∈ S', μ a b ∈ S₂)
include st st' st₂ eqv mem

theorem isCross_sys : IsCross (𝔉.sys (fun γ => ρ γ) S) (𝔊.sys (fun γ => ρ' γ) S') (((𝔉.prod 𝔊).res e).sys (fun γ => ρ₂ γ) S₂) e.symm id μ := by
  have ne {a b} (n : μ a b ≠ 0) : a ≠ 0 ∧ b ≠ 0 := by constructor <;> rintro rfl <;> simp at n
  refine ⟨valid_sys v st, valid_sys w st', valid_sys (Cut.Twist.prod v w e).valid st₂, by simp, eqv, ?_, ?_⟩ <;> simp only [mem_sub, mem_null, List.map_id]
  · exact fun r _ a i b j => ⟨mem a i.1 b j.1, fun n => (ne n).imp i.2 j.2⟩
  · exact fun r _ a _ b _ z n => z.imp (· (ne n).1) (· (ne n).2)

theorem exists_cross [TopologicalSpace C] [IsTopologicalAddGroup C] {z z'} (a : IsCh 𝔉 ρ S (n + 1) z) (b : IsCh 𝔊 ρ' S' (n' + 1) z') :
    ∃ Z, IsCh ((𝔉.prod 𝔊).res e) ρ₂ S₂ (n + n' + 1) Z ∧ ∀ r, HasSum (fun t => sh r t • μ (z t.1) (z' t.2)) (Z r) ∧
      HasSum (fun t => sh r t • μ (del 𝔉 z t.1) (z' t.2) + (-1 : ℤ) ^ n • sh r t • μ (z t.1) (del 𝔊 z' t.2)) (del ((𝔉.prod 𝔊).res e) Z r) := by
  have h := isCross_sys v w e μ st st' st₂ eqv mem
  have V := (Cut.Twist.prod v w e).valid
  have m := h.isHom.deg (KunnethModels.tmul_mem (R := R) a.deg b.deg (Nat.cast_add n n').symm)
  rw [add_zero] at m
  obtain ⟨Z, c, eq⟩ := exists_isEquivariantChain_chainOfFun_eq V st₂ m
  refine ⟨Z, c, fun r => ?_⟩
  rw [← a.mixed.funOfChain_chainOfFun v, ← b.mixed.funOfChain_chainOfFun w, ← c.mixed.funOfChain_chainOfFun V, eq, ← co_d V st₂, h.isHom.comm, d_tmul h.left.isDifferentialGraded₂ h.right.isDifferentialGraded₂ a.deg]
  simp only [← co_d v st, ← co_d w st', map_add, map_zsmul, Pi.add_apply, Pi.smul_apply]
  exact ⟨co_map v w e h _ _ r, (co_map v w e h _ _ r).add ((co_map v w e h _ _ r).const_smul _)⟩

end

theorem crossProduct_isPer_and_hasSum_boundary (v : 𝔉.Valid) (w : 𝔊.Valid) {Δ Δ' c c'} (a : 𝔉.IsPer Δ (n + 1) c) (b : 𝔊.IsPer Δ' (n' + 1) c') : Sup (𝔉.prod 𝔊) (Δ.prod Δ') (n + n' + 1) (cr c c') ∧
    ∀ r, HasSum (fun t => sh r t * (c t.1 * c' t.2)) (cr c c' r) ∧
      HasSum (fun t => sh r t * (del 𝔉 c t.1 * c' t.2) + (-1) ^ n * (sh r t * (c t.1 * del 𝔊 c' t.2))) (del (𝔉.prod 𝔊) (cr c c') r) := by
  obtain ⟨Z, k, h⟩ := exists_cross (ρ := 1) (ρ' := 1) (ρ₂ := 1) (S := ⊤) (S' := ⊤) (S₂ := ⊤) (valid_res v Δ) (valid_res w Δ') (Δ.prodEquiv Δ') (LinearMap.mul ℤ ℤ)
    (by simp) (by simp) (by simp) (by simp) (by simp) ⟨sup_res.2 a.toSup, by simp, fun γ => a.inv γ γ.2⟩ ⟨sup_res.2 b.toSup, by simp, fun γ => b.inv γ γ.2⟩
  obtain rfl : cr c c' = Z := funext fun r => Cut.finsum_eq ((h r).1.congr_fun fun _ => mul_comm ..)
  exact ⟨sup_res.1 k.sup, h⟩

variable {α : G →* Equiv.Perm 𝒜} {α' : G' →* Equiv.Perm 𝒜'} {good : Set 𝒜} {good' : Set 𝒜'} {f : List 𝒜 → List I → ℤ} {f' : List 𝒜' → List I' → ℤ}
  (β : G × G' →* Equiv.Perm (𝒜 × 𝒜')) (hβ : ∀ γ a, β γ a = (α γ.1 a.1, α' γ.2 a.2))

include hβ in
theorem exists_fund (h : 𝔉.IsFund D α good f) (h' : 𝔊.IsFund D' α' good' f') :
    ∃ F, (𝔉.prod 𝔊).IsFund (D + D') β (good ×ˢ good') F ∧ ∀ a, F [a] = cr (f [a.1]) (f' [a.2]) := by
  have v := h.valid; have w := h'.valid
  have V : (𝔉.prod 𝔊).Valid := (Cut.Twist.prod v w (.refl _)).valid
  have st (a) : stab β [a] = (stab α [a.1]).prod (stab α' [a.2]) := by ext; simp [mem_stab₁, Subgroup.mem_prod, hβ, Prod.ext_iff]
  have ix {a b} (i : a ∈ good ×ˢ good') (j : b ∈ good ×ˢ good') : (stab β [a]).relIndex (stab β [b]) ≠ 0 := by
    rw [st, st]
    refine Subgroup.relIndex_inf_ne_zero (H := (stab α [a.1]).comap (.fst G G')) (K := (stab α' [a.2]).comap (.snd G G')) ?_ ?_ <;> rw [Subgroup.relIndex_comap]
    · exact mt (Subgroup.relIndex_eq_zero_of_le_right (Subgroup.le_prod_iff.1 le_rfl).1) (h.comm _ i.1 _ j.1).1.1
    · exact mt (Subgroup.relIndex_eq_zero_of_le_right (Subgroup.le_prod_iff.1 le_rfl).2) (h'.comm _ i.2 _ j.2).1.1
  have du (a) (i : a ∈ good ×ˢ good') : (𝔉.prod 𝔊).IsDual (stab β [a]) (D + D') (cr (f [a.1]) (f' [a.2])) := st a ▸ (h.dual _ i.1).prod v w (h'.dual _ i.2)
  obtain ⟨c, sim⟩ : ∃ c, ∀ a ∈ good ×ˢ good', Sim (𝔉.prod 𝔊) (stab β [a]) (D + D') (cr (f [a.1]) (f' [a.2])) c := by
    obtain e | ⟨⟨a, a'⟩, i, i'⟩ := (good ×ˢ good').eq_empty_or_nonempty; simp [e]
    have s {a a'} (i : a ∈ good) (i' : a' ∈ good') (r) := ((crossProduct_isPer_and_hasSum_boundary v w (h.dual a i).1 (h'.dual a' i').1).2 r).1
    refine ⟨cr (f [a]) (f' [a']), fun (b, b') j => .trans V (c' := cr (f [a]) (f' [b'])) ?_ (.index V ?_ (ix j (b := (a, b')) ⟨i, j.2⟩))⟩ <;> rw [st]
    · obtain ⟨p, q⟩ := crossProduct_isPer_and_hasSum_boundary (n := D + 1) v w (h.per [a, b] (by simpa using ⟨i, j.1⟩)) (h'.dual b' j.2).1
      rw [add_right_comm D] at p
      exact ⟨_, p.le (Subgroup.prod_mono (stab_anti (by simp)) le_rfl), fun r => ((s j.1 j.2 r).sub (s i j.2 r)).unique ((q r).2.congr_fun fun t => by
        rw [← fam_edge h.1 i j.1, del_eq_zero.2 (h'.dual b' j.2).closed]; ring)⟩
    · obtain ⟨p, q⟩ := crossProduct_isPer_and_hasSum_boundary (n' := D' + 1) v w (h.dual a i).1 (h'.per [a', b'] (by simpa using ⟨i', j.2⟩))
      refine ⟨fun r => (-1) ^ D * cr (f [a]) (f' [a', b']) r, (p.le (Subgroup.prod_mono le_rfl (stab_anti (by simp)))).mono (by simp +contextual), fun r => ?_⟩
      rw [(p.lf V).del_mul]
      refine ((s i j.2 r).sub (s i i' r)).unique (((q r).2.mul_left _).congr_fun fun t => ?_)
      rw [← fam_edge h'.1 i' j.2, del_eq_zero.2 (h.dual a i).closed]; rcases neg_one_pow_eq_or ℤ D with e | e <;> rw [e] <;> ring
  have nil : cr (f []) (f' []) = 0 := by ext; simp [cr, h.nil]
  refine (fund_extend V (good := good ×ˢ good') (fun γ a i => hβ γ a ▸ ⟨h.good_act _ _ i.1, h'.good_act _ _ i.2⟩) (fun a i b j => ⟨⟨ix i j⟩, ⟨ix j i⟩⟩)
    (fun a => cr (f (a.map Prod.fst)) (f' (a.map Prod.snd))) c (·.length ≤ 1) (by simp) (by simp) (by intros; omega) nil (fun γ a l => ⟨by simpa, fun r => ?_⟩) ?_
    fun a i => ⟨du a i, sim a i⟩).imp fun F k => ⟨k.1, fun a => k.2 [a] le_rfl⟩
  · refine (finsum_eq_of_bijective _ ((Equiv.mk _ _ (inv_mv v γ.1) (mv_inv v γ.1)).prodCongr ⟨_, _, inv_mv w γ.2, mv_inv w γ.2⟩).bijective fun t => ?_).symm
    rw [← h.eqv γ.1, ← h'.eqv γ.2]
    simp [comp_def, hβ, sh, ez_list_map_map, Fib.prod, (List.map_injective_iff.2 ((act_inj v γ.1).prodMap (act_inj w γ.2))).eq_iff]
  rintro (_ | ⟨a, _ | _⟩) l g
  · simp only [List.map_nil, nil]; exact ⟨Sup.zero.per fun _ _ _ => rfl, by simp [bdry]⟩
  · exact ⟨(du a (g a (by simp))).1, fun t n b => ((du a (g a (by simp))).closed t n b).trans (by simp [cob, nil])⟩
  · simp at l

variable (R Y Y') in
def box : (Y → R) →ₗ[R] (Y' → R) →ₗ[R] Y × Y' → R := (LinearMap.mul R _).flip.compl₁₂ (.funLeft R R Prod.fst) (.funLeft R R Prod.snd)

variable [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [Group Y'] [TopologicalSpace Y'] [IsTopologicalGroup Y'] (σ : Scal Γ Y α good) (σ' : Scal Γ' Y' α' good')
  {Ψ : Sys R Γ J A} {Ψ' : Sys R Γ' J' B} {Θ : Sys R (Γ × Γ') (J × J') C} {ν : A →ₗ[R] B →ₗ[R] C} {F : List (𝒜 × 𝒜') → List (I × I') → ℤ}

variable (R) in
theorem isCross_fibre (v : 𝔉.Valid) (w : 𝔊.Valid) : IsCross (σ.fibre R 𝔉) (σ'.fibre R 𝔊) ((σ.prod σ' β hβ).fibre R (𝔉.prod 𝔊)) id id (box R Y Y') :=
  isCross_sys v w (.refl _) _ (σ.isSoft 1).stable (σ'.isSoft 1).stable ((σ.prod σ' β hβ).isSoft 1).stable (fun _ _ _ => rfl) fun a i b j =>
    ⟨(j.1.comp_continuous continuous_snd).mul (i.1.comp_continuous continuous_fst), .of_support_subset_isCompact (IsCompact.prod i.2.1 j.2.1)
      fun y (n : b y.2 * a y.1 ≠ 0) => ⟨subset_closure (right_ne_zero_of_mul n), subset_closure (left_ne_zero_of_mul n)⟩,
      fun u m x => congrArg₂ (· * ·) (j.2.2 u.2 m.2 x.2) (i.2.2 u.1 m.1 x.1)⟩

theorem map_cls (h : 𝔉.IsFam D α good f) (h' : 𝔊.IsFam D' α' good' f') (eq : ∀ a, F [a] = cr (f [a.1]) (f' [a.2])) (γ γ') :
    (isCross_fibre R β hβ σ σ' h.valid h'.valid).map (𝔉.cls f (σ.ℓ γ) (Sys.of _) (fun _ => 1) ⊗ₜ 𝔊.cls f' (σ'.ℓ γ') (Sys.of _) fun _ => 1) =
      (𝔉.prod 𝔊).cls F ((σ.prod σ' β hβ).ℓ (γ, γ')) (Sys.of _) fun _ => 1 := by
  have v := h.valid; have w := h'.valid
  let _ : TopologicalSpace R := ⊥
  have := discreteTopology_bot R
  refine (chainOfFun_funOfChain (Cut.Twist.prod v w (.refl _)).valid ((σ.prod σ' β hβ).isSoft (R := R) 1).stable _).symm.trans (congrArg (ch _ _ _) (funext fun r => ?_))
  refine (co_map v w (.refl _) (isCross_fibre R β hβ σ σ' v w) (ch _ _ _ (topCycle f (σ.ℓ γ) fun _ => 1)) (ch _ _ _ (topCycle f' (σ'.ℓ γ') fun _ => 1)) r).unique ?_
  rw [(isCh_topCycle_and_del_eq_zero (σ.isSoft γ) h (σ.isSection γ (1 : R))).1.mixed.funOfChain_chainOfFun v, (isCh_topCycle_and_del_eq_zero (σ'.isSoft γ') h' (σ'.isSection γ' (1 : R))).1.mixed.funOfChain_chainOfFun w]
  refine Pi.hasSum.2 fun y => ?_
  rw [eq, zsmul_one]
  refine (((crossProduct_isPer_and_hasSum_boundary v w (h.per [σ.ℓ γ y.1] (by simp [Scal.ℓ, σ.lat_good])) (h'.per [σ'.ℓ γ' y.2] (by simp [Scal.ℓ, σ'.lat_good]))).2 r).1.map (Int.castAddHom R)
    continuous_of_discreteTopology).congr_fun fun t => ?_
  simp [box, topCycle, mul_comm]

theorem isCross_scal (v : 𝔉.Valid) (w : 𝔊.Valid) (b : IsCross Ψ Ψ' Θ id id ν) :
    IsCross (σ.sys 𝔉 Ψ) (σ'.sys 𝔊 Ψ') ((σ.prod σ' β hβ).sys (𝔉.prod 𝔊) Θ) Cross.mid Cross.mid (box R Y Y') := by
  have k := isCross_fibre R β hβ σ σ' v w
  refine ⟨σ.valid v b.left, σ'.valid w b.right, Scal.valid _ (Cut.Twist.prod v w (.refl _)).valid b.valid,
    fun γ i => Prod.ext rfl (b.act (γ.1.2, γ.2.2) (i.1.2, i.2.2)), fun _ _ _ => rfl, fun r n => ?_, fun r n => ?_⟩
  · simpa only [Fib.tot, Fib.sys, List.map_map, comp_def, Cross.mid, id] using k.sub ((r.map Cross.mid).map Prod.fst) (by simpa)
  · simpa only [Fib.tot, Fib.sys, List.map_map, comp_def, Cross.mid, id] using k.null ((r.map Cross.mid).map Prod.fst) (by simpa)

theorem unitLift (h : 𝔉.IsFund D α good f) {g} (fr : Scal.Framed Ψ .univ g) : (σ.sys 𝔉 Ψ).IsUnitLift Ψ.act id D (σ.lift 𝔉 Ψ D f g · 1) := by
  obtain ⟨τ, hτ, -⟩ := σ.isCarrier h fr
  exact (σ.isLift h.1 fr hτ).unitLift hτ (fun _ => Scal.mem_base.2 (by simp)) fun _ => rfl

theorem htpy (h : 𝔉.IsFund D α good f) (h' : 𝔊.IsFund D' α' good' f') (even : Even D) (hF : (𝔉.prod 𝔊).IsFund (D + D') β (good ×ˢ good') F)
    (eq : ∀ a, F [a] = cr (f [a.1]) (f' [a.2])) (b : IsCross Ψ Ψ' Θ id id ν) {g g'} (fr : Scal.Framed Ψ .univ g) (fr' : Scal.Framed Ψ' .univ g')
    (fr₂ : Scal.Framed Θ .univ (Prod.map g g')) {Φ : Sys R _ _ E} {μ} (P : Sys.IsPairing ((σ.prod σ' β hβ).sys (𝔉.prod 𝔊) Θ) Θ Φ μ)
    (cst : ∀ s t, Θ.sub s ≤ Θ.sub t) (nl : ∀ s, Θ.null s ≤ Θ.null (Cross.rect s)) :
    Htpy R (D + D') (Sys.real _ Θ Φ μ ((isCross_scal β hβ σ σ' h.valid h'.valid b).lift (σ.lift 𝔉 Ψ D f g · 1) (σ'.lift 𝔊 Ψ' D' f' g' · 1)))
      (Sys.pairing _ Θ Φ μ ((σ.prod σ' β hβ).lift (𝔉.prod 𝔊) Θ (D + D') F (Prod.map g g') · 1)) := by
  have a := isCross_scal β hβ σ σ' h.valid h'.valid b
  have k := isCross_fibre R β hβ σ σ' h.valid h'.valid
  obtain ⟨L, N⟩ := a.exists_lift b (unitLift σ h fr) (unitLift σ' h' fr') (by simpa) (hF.valid.ofFibre b.valid _ _) fun _ _ => rfl
  have := (σ.prod σ' β hβ).htpy hF fr₂ P (L := fun s r => r • L s) (fun τ hτ => N.lift.isLift (Ψ₀ := Scal.base Θ .univ) a.valid hτ fun _ _ => rfl) 1 fun j _ => by
    obtain ⟨y, -, -, e⟩ := N.vertex j
    have m : ((σ.prod σ' β hβ).sys (𝔉.prod 𝔊) Θ).cover.IsMap ((σ.prod σ' β hβ).fibre R (𝔉.prod 𝔊)) id Prod.fst id := Fib.isMap_tot_fst
    refine ⟨-Sys.map _ _ Prod.fst id y, ?_⟩
    rw [map_neg, (m.isHom a.cover.valid k.valid).comm, e, map_sub, a.lift_vertex, a.cover.map_map k Fib.isMap_tot_fst Fib.isMap_tot_fst m (fun _ => rfl) fun _ _ => rfl,
      σ.map_lift h.1 fr trivial, σ'.map_lift h'.1 fr' trivial, map_cls β hβ σ σ' h.1 h'.1 eq, one_smul, one_smul, neg_sub]
    exact (add_sub_cancel _ _).symm
  simp only [one_smul, P.pairing_eq cst N.lift.1] at this
  exact (P.htpy_near cst nl N).trans this

end ArtinAllFields.Ch.CrossFund
