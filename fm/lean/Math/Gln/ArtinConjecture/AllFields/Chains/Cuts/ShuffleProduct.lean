import Gln.ArtinConjecture.AllFields.Chains.Cuts.OrientedBundle
import Gln.ArtinConjecture.AllFields.Chains.Cuts.PeriodicDuality
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Ch.Cut
open Models Shuffle
open Fn (Cell valid_res)
variable {Γ G G' I J X : Type} [Group Γ] [Group G] [Group G'] {𝔉 : Fib G I} {𝔊 : Fib G' J}

theorem hasSum_ev {P : X → Prop} {w} (m : w ∈ sp P) {g : X → I → ℤ} {b : X → ℤ} (h : ∀ x, P x → HasSum (g x) (b x)) :
    HasSum (fun i => ev (g · i) w) (ev b w) := by
  induction m using AddSubgroup.closure_induction with
  | mem _ m => obtain ⟨x, p, rfl⟩ := m; simpa using h x p
  | zero => simp
  | add _ _ _ _ a b => simpa using a.add b
  | neg _ _ a => simpa using a.neg

theorem cf_ev_eq_ev_cf (g : X → C 𝔉 triv) (w t) : cf (ev g w) t = ev (fun x => cf (g x) t) w := map_ev ((Pi.evalAddMonoidHom _ t).comp cf) g w

def Twist.prod (v : 𝔉.Valid) (w : 𝔊.Valid) (e : Γ ≃* G × G') : Twist 𝔉 𝔊 ((𝔉.prod 𝔊).res e) where
  ι := e.symm.toMonoidHom.comp (.inr G G')
  q := (MonoidHom.fst G G').comp e.toMonoidHom
  mv γ := 𝔊.act (e γ).2
  base := v
  fib := w
  surj := Prod.fst_surjective.comp e.surjective
  ex γ := by simpa [e.symm_apply_eq, Prod.ext_iff] using eq_comm
  mv_ι := by simp
  mv_mul := by simp [w.act_mul]
  admissibleMapIff _ _ := admissible_map_act_iff w
  mv_bd _ := w.bd_act _
  act _ := rfl
  ok _ := .rfl
  bd _ := .rfl

theorem hasSum_prod (v : 𝔉.Valid) (w : 𝔊.Valid) (e : Γ ≃* G × G') {s t} (a : Cell 𝔉 s) (b : Cell 𝔊 t) (r) :
    HasSum (fun x : List I × List J => cf (gen 𝔉 triv s 1) x.1 * cf (gen 𝔊 triv t 1) x.2 * ez (fun u => if u = r then 1 else 0) x.1 x.2)
      (cf (ez (gen ((𝔉.prod 𝔊).res e) triv · 1) s t) r) := by
  have k : HasSum (fun γ => ez (fun u => if u = r then 1 else 0) (s.map (𝔉.act (e γ).1)) (t.map (𝔊.act (e γ).2)))
      (cf (ez (gen ((𝔉.prod 𝔊).res e) triv · 1) s t) r) := by
    obtain ⟨z, z1, z2⟩ := exists_finsupp_eilenbergZilber_eq_sum s t
    simp only [ez_list_map_map, z2, Finsupp.sum, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]
    refine hasSum_sum fun u m => HasSum.const_smul _ ?_
    obtain ⟨n, -, p, q⟩ := z1 u m
    refine (hasSum_orb (Twist.prod v w e).valid (s := u) ⟨n, ⟨v.admissibleAnti₂ (fun i => (p i).1) a.2.1, w.admissibleAnti₂ (fun i => (q i).1) b.2.1⟩,
      not_or.2 ⟨mt (v.bd_anti fun i => (p i).2) a.2.2, mt (w.bd_anti fun i => (q i).2) b.2.2⟩⟩ 1 r).congr_fun fun γ => ?_
    rw [mul_one]; congr
  simp only [coeffFun_generator v a.2.1, coeffFun_generator w b.2.1]
  refine ((((Fn.mv_free v a.1).prodMap (Fn.mv_free w b.1)).comp e.injective).hasSum_iff fun x m => ?_).1 (k.congr_fun fun γ => ?_)
  · rw [ite_zero_mul_ite_zero, if_neg, zero_mul]
    rintro ⟨⟨-, γ, p⟩, -, δ, q⟩; exact m ⟨e.symm (γ, δ), by simp [p, q]⟩
  · rw [comp_apply, if_pos ⟨a, (e γ).1, rfl⟩, if_pos ⟨b, (e γ).2, rfl⟩, one_mul, one_mul]; rfl

theorem Dual.prod {D D' z z'} (h : Dual 𝔉 D z) (h' : Dual 𝔊 D' z') (e : Γ ≃* G × G') : ∃ x, Dual ((𝔉.prod 𝔊).res e) (D + D') x ∧
    cf x = fun r => ∑ᶠ t : List I × List J, cf z t.1 * cf z' t.2 * ez (fun u => if u = r then 1 else 0) t.1 t.2 := by
  obtain ⟨w, R, rfl⟩ := h.exists_rep
  obtain ⟨w', R', rfl⟩ := h'.exists_rep
  obtain ⟨τ, K⟩ := (Twist.prod h.valid h'.valid e).exists_deck triv triv fun _ => rfl
  have f (x) : Fix τ x := (Twist.prod h.valid h'.valid e).surj.forall.2 fun γ =>
    C.ind (by simp) (fun t a _ _ _ => (K.act γ t a).trans (gen_act (ρ := triv) h'.valid (e γ).2 t a)) (by simp +contextual) x
  obtain ⟨E, x, du, ex, eq⟩ := K.dual R h' fun γ => by rw [f _ γ, sub_self]; exact zero_mem _
  refine ⟨_, du, funext fun r => (finsum_eq ?_).symm⟩
  have k : E x = ev (fun s => ev (fun t => ez (gen ((𝔉.prod 𝔊).res e) triv · 1) s t) w') w := by
    rw [ex (f _), tn_eq_ev_gen, map_ev]
    refine ev_congr R.supp fun s a => ?_
    rw [tn_eq_ev_gen, map_ev, map_ev]; exact ev_congr R'.supp fun t b => eq _ _ _ a.2.2.1 b.2.2.1
  simp only [k, tn_eq_ev_gen, cf_ev_eq_ev_cf]
  refine (hasSum_ev R.supp fun s a => hasSum_ev R'.supp fun t b => hasSum_prod h.valid h'.valid e a.2 b.2 r).congr_fun fun x => ?_
  have l {X : Type} (a : ℤ) (g : X → ℤ) (w) : ev (fun x => a * g x) w = a * ev g w := (map_ev (AddMonoidHom.mulLeft a) g w).symm
  have r {X : Type} (a : ℤ) (g : X → ℤ) (w) : ev (fun x => g x * a) w = ev g w * a := (map_ev (AddMonoidHom.mulRight a) g w).symm
  simp only [l, r]

theorem isDual_prod {Δ Δ' D D' c c'} (v : 𝔉.Valid) (w : 𝔊.Valid) (h : 𝔉.IsDual Δ D c) (h' : 𝔊.IsDual Δ' D' c') :
    (𝔉.prod 𝔊).IsDual (Δ.prod Δ') (D + D') fun r => ∑ᶠ t : List I × List J, c t.1 * c' t.2 * ez (fun u => if u = r then 1 else 0) t.1 t.2 := by
  obtain ⟨z, a, rfl⟩ := exists_dual v h
  obtain ⟨z', b, rfl⟩ := exists_dual w h'
  obtain ⟨x, k, e⟩ := a.prod b (Δ.prodEquiv Δ')
  rw [← e]; exact Dual.isDual (𝔉 := 𝔉.prod 𝔊) (Δ := Δ.prod Δ') (D := D + D') (Twist.prod v w (.refl _)).valid k

end ArtinAllFields.Ch.Cut
