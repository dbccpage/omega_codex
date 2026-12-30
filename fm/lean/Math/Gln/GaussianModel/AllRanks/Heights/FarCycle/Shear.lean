import Gln.GaussianModel.AllRanks.Line.Diagonal
import Gln.GaussianModel.AllRanks.AmbientModel.LucasCongruence

namespace Grand.FarCycle
open GaussianFoundations Maass Filter Polynomial Grand.Line
open RankTwoForms.Planes hiding Frame
open GaussianFoundations.Motives (Qbar)
open scoped TensorProduct

theorem rem₂_shear_rem₂ {K : Type} [Field K] {a c c' : K} {m m' n : ℕ} (l : m + n ≤ m') (g) :
    rem₂ ((X - C c) ^ m) ((X - C c') ^ n) (shear a (rem₂ ((X - C (c + a * c')) ^ m') ((X - C c') ^ n) g)) = rem₂ ((X - C c) ^ m) ((X - C c') ^ n) (shear a g) := by
  induction g using TensorProduct.inductionOn with
  | add _ _ h k => simp only [LinearMap.map_add, map_add (shear a), h, k]
  | tmul p q =>
    refine (rem₂_shear_rem ((monic_X_sub_C c').pow n) ((p %ₘ (X - C (c + a * c')) ^ m') ⊗ₜ q)).trans ?_
    conv_rhs => rw [← modByMonic_add_div p ((X - C (c + a * c')) ^ m'), TensorProduct.add_tmul, map_add, map_add, shear_split (p := _ * _),
      rem₂_shear ((pow_dvd_pow _ l).mul_right _), add_zero]

variable {τ : Scale} {Q Q' : Width τ} [Q.Linear] [Q'.Linear] {k : Lin} [Tensor k] {𝓜 : Ordinary (Adm (τ := τ)) k} {F : 𝓜.Frame Q} {F' : 𝓜.Frame Q'} {ψ β : ℝ}

local notation "𝐍" => Width.N τ

theorem monic_root (c : Qbar) (z : 0 ≤ ψ) : IsMonic Adm 𝐍 ((𝐍).root c ψ) ψ := .root (by simp) z

theorem oper_shear_eq_zero (P : Pair F F') (z : 0 ≤ ψ) (b : 0 ≤ β) {a c c' x} (h : F.rem Unit ((𝐍).root (c + a * c') (ψ + β)) (F'.rem Unit ((𝐍).root c' β) x) = 0) :
    P.oper (fun i => rem₂ ((𝐍).root c ψ i) ((𝐍).root c' β i) ∘ₗ (shear a).toLinearMap) x = 0 := by
  have T := (IsOper₂.rem (monic_root (τ := τ) c z) (monic_root c' b)).comp (.shear (.adm a))
  have S := IsOper₂.rem (monic_root (τ := τ) (c + a * c') (add_nonneg z b)) (monic_root c' b)
  have e := (P.within_top x).oper_oper T S <| .of_forall fun _ _ m =>
    map_mem_rect m (fun _ => degree_modByMonic_le_left.trans_lt) fun _ => degree_modByMonic_le_left.trans_lt
  rw [P.oper_rem (monic_root _ (add_nonneg z b)) (monic_root c' b), h, map_zero] at e
  rw [e]
  refine DFunLike.congr_fun (P.oper_congr T (.of_forall fun i g => ?_)) x
  exact (rem₂_shear_rem₂ ((𝐍).len_add_le z b i) g).symm

theorem mem_box (P : Pair F F') (p : 0 < Q.scale) (p' : 0 < Q'.scale) (z : 0 ≤ ψ) (b : 0 ≤ β) {c c' x} :
    x ∈ F.kernel Unit 1 c (ψ / Q.scale) ⊔ F'.kernel Unit 1 c' (β / Q'.scale) ↔ F.rem Unit ((𝐍).root c ψ) (F'.rem Unit ((𝐍).root c' β) x) = 0 := by
  rw [P.rem_rem_eq_zero (monic_root c z) (monic_N p' (monic_root c' b))]
  congr! 2 <;> ext <;> rw [Line.mem_ker]
  exacts [mem_kernel p (by simp) z, mem_kernel p' (by simp) b]

theorem exists_shear_box (P : Pair F F') (p : 0 < Q.scale) (z : 0 ≤ ψ) (b : 0 ≤ β) {v : ℝ} (v0 : 0 ≤ v) (l : Q.scale + v < Q'.scale) (a : Qbar) :
    letI box c ψ c' := F.kernel Unit 1 c (ψ / Q.scale) ⊔ F'.kernel Unit 1 c' (β / Q'.scale)
    ∃ S : k.Map Unit Unit, ∀ c c', F'.polys Unit (v / Q'.scale) ⊓ S.preimage (box c (ψ + β) c') ∈
      Set.Icc (box (c + a * c') (ψ + β + β) c' ⊓ F'.polys Unit (v / Q'.scale)) (box (c + a * c') ψ c') := by
  have p' : 0 < Q'.scale := by linarith
  have z' := add_nonneg z b
  have w {x} (m : x ∈ F'.polys Unit (v / Q'.scale)) := P.within_polys Q.ratio_self (ratio_N p' ((𝐍).ratio_len v0)) (x := x) ⟨by simp [F.polys_eq_top], m⟩
  have fit : ∀ᶠ i in τ.𝒰, rect 1 1 (Q i) ((𝐍).len v i) ≤ (rect 1 1 (Q i) (Q' i)).comap (shear a).toLinearMap :=
    (le_of_ratio ((𝐍).ratio_add Q.ratio_scale ((𝐍).ratio_len v0)) Q'.ratio_scale l).mono fun _ l => rect_le fun _ _ _ _ u v => rect_mono le_rfl l (shear_mem_rect u v)
  refine ⟨P.oper fun _ => (shear a).toLinearMap, fun c c' => ⟨fun x ⟨h, m⟩ => ⟨m, Lin.Map.mem_preimage.2 ((mem_box P p p' z' b).2 ?_)⟩, fun x ⟨m, h⟩ => ?_⟩⟩
  · rw [← P.oper_rem (monic_root c z') (monic_root c' b), (w m).oper_oper (.rem (monic_root c z') (monic_root c' b)) (.shear (.adm a)) fit]
    exact oper_shear_eq_zero P z' b ((mem_box P p p' (add_nonneg z' b) b).1 h)
  have R := IsOper₂.rem (monic_root (τ := τ) (c + a * c') z) (monic_root c' b)
  have e := oper_shear_eq_zero P z b (a := -a) (c := c + a * c') (c' := c') (by simpa using (mem_box P p p' z' b).1 (Lin.Map.mem_preimage.1 h))
  rw [(w m).oper_oper (R.comp (.shear (.adm _))) (.shear (.adm a)) fit, ← P.oper_congr R (by simp), P.oper_rem (monic_root _ z) (monic_root c' b)] at e
  exact (mem_box P p p' z b).2 e

theorem exists_shear (P : Pair F F') (p : 0 < Q.scale) (z : 0 ≤ ψ) (b : 0 ≤ β) (l : Q.scale + β < Q'.scale) (a : Qbar) : ∃ S : k.Map Unit Unit, ∀ c c',
    F'.polys Unit (β / Q'.scale) ⊓ S.preimage (F.kernel Unit 1 c ((ψ + β) / Q.scale) ⊔ F'.kernel Unit 1 c' (β / Q'.scale)) ∈
      Set.Icc (F.kernel Unit 1 (c + a * c') ((ψ + β + β) / Q.scale) ⊓ F'.polys Unit (β / Q'.scale)) (F.kernel Unit 1 (c + a * c') (ψ / Q.scale)) := by
  have p' : 0 < Q'.scale := by linarith
  refine (exists_shear_box P p z b b l a).imp fun S h c c' => ⟨le_trans (inf_le_inf_right _ le_sup_left) (h c c').1, fun x m => ?_⟩
  have e := (mem_box P p p' z b).1 ((h c c').2 m)
  rw [F'.rem_of_mem (monic_N p' (monic_root c' b)) m.1] at e
  exact (mem_kernel p (by simp) z).2 e

end Grand.FarCycle
