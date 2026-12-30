import Gln.GaussianModel.Arakelov.Eigenspaces.RationalSubspaces

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Eigen
open GaussianCohomology Matrix Filter Topology GaussianVarieties Setting Ground
open RankTwoForms.Planes (Adm)
open Arakelov.Transfer (Ruler letter Letter)
variable [Ground] [Plain] {J Λ ν α : Type} [Fintype J] [Fintype Λ] [DecidableEq Λ] [Fintype ν] [DecidableEq ν] {S : Set GaussianFoundations.Site} {ε : ℝ} {U : Ruler} {𝔖 : Scene J Λ U}
  (𝒟 : 𝔖.Descent ν S) {K n w : ℕ}

seal Scene.act

theorem Scene.act_sum (s : Finset α) {A : α → Mats Λ ν U} (h : ∀ a, A a ∈ 𝔖.adm ν) : 𝔖.act (∑ a ∈ s, A a) = ∑ a ∈ s, 𝔖.act (A a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, 𝔖.act_add (h a) (sum_mem fun a _ => h a), ih]

theorem mem_of_units [Fintype α] {e : α → α → 𝔖.M ν} (mul : ∀ a b c, e a b * e b c = e a c) (sum : ∑ a, e a a = 1) {A B : (𝔖.M ν)ˣ} {k} {o m : α}
    (hA : ∀ a, Commute (e a a) A) (hB : ∀ a b, Commute (e a b) B) (hk : ∀ a b, Commute (e a b) k) (cell : ∀ a, e a a ∈ ops 𝒟.ℱ) (a : ∀ l, A * e l o ∈ ops 𝒟.ℱ)
    (b : B * e m o ∈ ops 𝒟.ℱ) (c : k * e m o ∈ ops 𝒟.ℱ) : A * B⁻¹.1 * k * A⁻¹.1 ∈ ops 𝒟.ℱ := by
  have mul' (a b c x) : e a b * (e b c * x) = e a c * x := by rw [← mul_assoc, mul]
  have inv {A : (𝔖.M ν)ˣ} {l} (c : Commute (e l l) A) (h : A * e l o ∈ ops 𝒟.ℱ) : e o l * A⁻¹.1 ∈ ops 𝒟.ℱ :=
    mem_of_inverse h (by simpa [mul_assoc, mul', ← c.left_comm] using cell l) (by simpa [mul_assoc, mul] using cell o) (by simp [mul_assoc, mul'])
  convert sum_mem (t := .univ) fun l _ => mul_mem (a l) (mul_mem (inv (hB ..) b) (mul_mem c (inv (hA l) (a l))))
  simp only [mul_assoc, (hB _ _).units_inv_right.left_comm, (hk _ _).left_comm, mul', ← Finset.mul_sum, ← Finset.sum_mul, sum, one_mul]

def bands (e : Λ) (f : Fin K × Fin n ≃ Fin w) : Matrix (Fin K) (Fin K) (ν → Matrix (Fin n) (Fin n) Qbar) →+* Matrix (ν × (Λ → Fin w)) (ν × (Λ → Fin w)) Qbar :=
  (reindexRingEquiv _ (((Equiv.refl ν).prodCongr (.funSplitAt e _)).trans ⟨fun p => (f.symm p.2.1, p.1, p.2.2), fun p => (p.2.1, f p.1, p.2.2), fun _ => by simp, fun _ => by simp⟩).symm).toRingHom.comp <|
    (blockDiagonalRingHom ..).comp <| .pi fun r => (compRingEquiv ..).toRingHom.comp (Pi.evalRingHom _ r.1).mapMatrix

theorem bands_apply (e : Λ) (f : Fin K × Fin n ≃ Fin w) (X) (p q : ν × _) : bands e f X p q =
    if p.1 = q.1 ∧ ∀ k ≠ e, p.2 k = q.2 k then X (f.symm (p.2 e)).1 (f.symm (q.2 e)).1 p.1 (f.symm (p.2 e)).2 (f.symm (q.2 e)).2 else 0 :=
  if_congr (by simp [funext_iff]) rfl rfl

theorem bands_rem (e : Λ) (f : Fin K × Fin n ≃ Fin w) {X c t} (h : ∀ (v : ν) p q, X p.1 q.1 v p.2 q.2 = Line.rem w (c v) t (f p) (f q)) : bands e f (.of X) = letter w (.rem e c t) := by
  ext p q; by_cases k : p.1 = q.1 <;> simp [bands_apply, h, letter, Letter.rem, k, jet_apply]

theorem rem_zero (t) (p q : Fin w) : Line.rem w (0 : Qbar) t p q = if p = q ∧ p < ⌈t * w⌉₊ then 1 else 0 := by
  obtain l | l := lt_or_ge p.1 ⌈t * w⌉₊
  · simp [Line.rem, l, (Polynomial.modByMonic_eq_self_iff (p := (.X ^ p.1 : Polynomial Qbar)) (Polynomial.monic_X_pow ⌈t * w⌉₊)).2 (by simpa), Fin.val_inj, eq_comm]
  · simp [Line.rem, l.not_gt, (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow (R := Qbar) _)).2 (pow_dvd_pow _ l)]

open Polynomial in
theorem isUnit_shifted {c : Qbar} (ne : c ≠ 0) (s) : IsUnit (of fun p q : Fin n => shifted c n s p q) := by
  refine vecMul_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (vecMulLinear _)).2 fun v h => ?_)
  have m := Transfer.monic_pow c n
  have : (X ^ s * ∑ p, C (v p) * X ^ p.1) %ₘ (X - C c) ^ n = 0 := Polynomial.ext fun q => (lt_or_ge q n).elim (fun l => by
    have := congrFun h ⟨q, l⟩
    simp only [Finset.mul_sum, ← smul_eq_C_mul, mul_smul_comm, ← modByMonicHom_apply, map_sum, map_smul]
    simpa [vecMul, dotProduct, shifted, mul_left_comm (v _), ← Finset.mul_sum, ne, pow_add] using this)
    fun l => coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt _ m).trans_le (by simpa))
  have := eq_zero_of_dvd_of_degree_lt ((IsCoprime.pow (by simpa using isCoprime_X_sub_C_of_isUnit_sub (a := c) (b := 0) (by simpa))).dvd_of_dvd_mul_left
    ((modByMonic_eq_zero_iff_dvd m).1 this)) (by simpa using degree_sum_fin_lt v)
  exact funext fun p => by simpa [Fin.val_inj] using congr(($this).coeff p)

set_option maxHeartbeats 600000 in
theorem Scene.Descent.exists_scalar (e : Λ) {c : ν → Qbar} (ne : ∀ v, c v ≠ 0) {k : ℕ} (two : 1 < k) (pos : 0 < ε) : letI C : Mats Λ ν U := fun u => diagonal fun p => c p.1 ^ (U.w u / k)
    C ∈ 𝔖.adm ν ∧ ∃ d : (𝔖.M ν)ˣ, 𝔖.Light (.range 𝔖.legs) ε d ∧ d * 𝔖.act C ∈ ops 𝒟.ℱ := by
  have ne' : ∀ v : Option ν, v.elim 1 c ≠ 0 := Option.forall.2 ⟨one_ne_zero, ne⟩
  obtain ⟨m, light, pm⟩ := (((tendsto_id.const_mul_atTop' two.pos).eventually (𝔖.eventually_light (ν := ν) (slow_shifted <| ne' ·) 1 (div_pos pos four_pos))).and (eventually_gt_atTop 0)).exists
  have : NeZero (k * m) := ⟨by positivity⟩
  let n (u) := U.w u / (k * m)
  let T := ∀ u, Matrix (Fin (k * m)) (Fin (k * m)) (ν → Matrix (Fin (n u)) (Fin (n u)) Qbar)
  let lift (X : T) : Mats Λ ν U := fun u => if h : k * m * n u = U.w u then bands e (finProdFinEquiv.trans (finCongr h)) (X u) else 0
  have ev : ∀ᶠ u in 𝔖.filter, k * m * n u = U.w u := (𝔖.dvd (by positivity)).mono fun _ => Nat.mul_div_cancel'
  have same {X A} (k : ∀ u h, bands e (finProdFinEquiv.trans (finCongr h)) (X u) = A u) : 𝔖.act (lift X) = 𝔖.act A := 𝔖.act_congr (ev.mono fun u h => (dite_eq_left_of_eq_true (eq_true h)).trans (k u h))
  have mul {X Y} (a : lift X ∈ 𝔖.adm ν) (b : lift Y ∈ 𝔖.adm ν) : 𝔖.act (lift X) * 𝔖.act (lift Y) = 𝔖.act (lift (X * Y)) :=
    (𝔖.act_mul a b).symm.trans (same fun u h => (map_mul ..).trans (by simp [lift, h])).symm
  have comm {X Y} (a : lift X ∈ 𝔖.adm ν) (b : lift Y ∈ 𝔖.adm ν) (h : ∀ u, Commute (X u) (Y u)) : Commute (𝔖.act (lift X)) (𝔖.act (lift Y)) := by rw [commute_iff_eq, mul a b, mul b a, (Commute.pi h).eq]
  have adm {X A} (a : A ∈ 𝔖.adm ν) (k : ∀ u h, bands e (finProdFinEquiv.trans (finCongr h)) (X u) = A u) : lift X ∈ 𝔖.adm ν :=
    fun j => (a j).congr ((𝔖.eventually.1 ev j).mono fun _ h => by simp [lift, h, k])
  have ring {X : T} (c) (l : ℕ) (h : ∀ u v p q, X u p.1 q.1 v p.2 q.2 = Line.rem (k * m * n u) (c v) (l / (k * m : ℕ)) (finProdFinEquiv p) (finProdFinEquiv q)) : lift X ∈ 𝒟.ring :=
    have k (u) (x : _ = U.w u) := bands_rem e (finProdFinEquiv.trans (finCongr x)) (X := X u) (c := c) (t := l / (k * m : ℕ)) fun _ _ _ => (h ..).trans (by simp [Line.rem, ← x])
    have r := 𝒟.letter_mem _ (Letter.allowed e c _); ⟨adm r.1 k, by rw [same (X := X) k]; exact r.2⟩
  have ceil (l n : ℕ) : ⌈(l / (k * m : ℕ) * (k * m * n : ℕ) : ℝ)⌉₊ = l * n := by rw [Nat.cast_mul _ n, ← mul_assoc, div_mul_cancel₀ _ (by positivity), ← Nat.cast_mul, Nat.ceil_natCast]
  let N (f : ν → Option ν) (l : Fin (k * m)) (u v) := of fun p q : Fin (n u) => shifted ((f v).elim 1 c) (n u) (n u * l) p q
  have unit (f) (g : _ → Fin _) := light (lift fun u => diagonal fun l => N f (g l) u) <| ev.mono fun u h => by
    simp only [lift, h, dite_true, bands_apply, diagonal_apply]
    refine ⟨.map _ (.map (diagonalRingHom ..) (Pi.isUnit_iff.2 fun _ => Pi.isUnit_iff.2 fun _ => isUnit_shifted (ne' _) _)), fun p q => ?_⟩
    split_ifs
    exacts [.inr ⟨_, ⟨n u, _, _, _⟩, by simp [h], ((add_comm ..).trans_lt (finProdFinEquiv (g _, _)).2).le.trans (h.le.trans (one_mul _).ge), rfl⟩, .inl rfl, .inl rfl]
  let l : Fin (k * m) := ⟨m, lt_mul_of_one_lt_left pm two⟩
  obtain ⟨⟨a, A, lA, hA⟩, ⟨b, B, lB, hB⟩, c', C, lC, hC⟩ := And.intro (unit (fun _ => none) id) (And.intro (unit (fun _ => none) fun _ => l) (unit some fun _ => l))
  have eq (u h) : bands e (finProdFinEquiv.trans (finCongr (m := U.w u) h)) (scalar (Fin (k * m)) fun v => c v ^ (n u * m) • (1 : Matrix (Fin (n u)) _ _)) = diagonal fun p => c p.1 ^ (U.w u / k) := by
    rw [show U.w u / k = n u * m from Nat.div_eq_of_eq_mul_right two.pos (by linarith)]; ext p q
    rw [bands_apply, diagonal_apply, scalar_apply, diagonal_apply]
    have := (finProdFinEquiv.trans (finCongr h)).symm.injective.eq_iff (a := p.2 e) (b := q.2 e)
    simp only [Prod.ext_iff, funext_iff] at this ⊢; split_ifs <;> (try simp only [Matrix.smul_apply, one_apply, Pi.zero_apply, Matrix.zero_apply, smul_eq_mul]) <;> grind
  have s : (fun u => diagonal fun p => c p.1 ^ (U.w u / k)) ∈ 𝔖.adm ν := fun j => .cases (fun v => Entries.const (V := fun _ => Bool) (W := fun _ => Unit)
    (f := fun i b _ => if b then c v ^ (U.w (𝔖.link j i) / k) else 0) (Adm.pow _ ((𝔖.link j).short.mono (.of_forall fun _ => Nat.div_le_self _ k))) fun _ b _ => by cases b; exacts [.inl rfl, .inr rfl])
    fun _ p q => ⟨p.1, p = q, (), by simp [diagonal_apply]⟩
  refine ⟨s, _, (((lA.mul lB.inv).mul lC).mul lA.inv).le (by linarith), ?_⟩
  replace s := adm s eq
  let E (a b) : T := fun _ => single a b 1
  have he (a b) : lift (E a b) ∈ 𝔖.adm ν := fun j => .const (Adm.const 1) fun _ _ _ => by
    simp only [lift]; split_ifs <;> simp only [bands_apply, E, single_apply, Matrix.zero_apply, true_or]; split_ifs <;> simp [one_apply, em']
  have cell (a) : 𝔖.act (lift (E a a)) ∈ ops 𝒟.ℱ := by
    have low (a : ℕ) := ring (X := fun _ => diagonal fun l => if l.1 < a then 1 else 0) 0 a fun u v p q => by
      have : (finProdFinEquiv p).1 < a * n u ↔ p.1 < a := by
        rw [← Nat.div_lt_iff_lt_mul p.2.pos, finProdFinEquiv_apply_val, Nat.add_mul_div_left _ _ p.2.pos, Nat.div_eq_of_lt p.2.2, zero_add]
      simp only [Pi.zero_apply, rem_zero, ceil, this, diagonal_apply, Equiv.apply_eq_iff_eq, Prod.ext_iff]
      by_cases x : p.1 = q.1 <;> by_cases y : q.1 < a <;> simp [x, y, one_apply]
    have := (sub_mem (low (a + 1)) (low a)).2
    rwa [← same (X := E a a) fun u h => ?_] at this
    simp only [Pi.sub_apply, lift, h, dite_true, ← map_sub, diagonal_sub, E, ← diagonal_single]; congr 2; ext1 l; simp only [Pi.single_apply, Fin.ext_iff]; split_ifs <;> first | omega | simp
  have red (f : ν → Option ν) (a : Fin (k * m)) : 𝔖.act (lift fun u => single a 0 fun v => ((f v).elim 1 c : Qbar) ^ (n u * a.1) • N f a u v) ∈ ops 𝒟.ℱ := by
    have r := ring (X := fun u => of fun a b : Fin (k * m) => if b = 0 then fun v => ((f v).elim 1 c : Qbar) ^ (n u * a.1) • N f a u v else 0) (f · |>.elim 1 c) 1 fun u v p q => by
      simp only [of_apply, Line.rem, ceil, one_mul]; split_ifs with z
      · simp [N, shifted, z, ne', add_comm]
      · exact (Polynomial.coeff_eq_zero_of_degree_lt ((Polynomial.degree_modByMonic_lt _ (Transfer.monic_pow ..)).trans_le
          (Polynomial.degree_le_of_natDegree_le (by simpa using le_add_left (Nat.le_mul_of_pos_right _ (Fin.pos_iff_ne_zero.2 z)))))).symm
    convert mul_mem (cell a) r.2; rw [mul (he _ _) r.1]; congr 2; ext u x y : 2
    rw [Pi.mul_apply]; obtain rfl | z := eq_or_ne x a
    exacts [by simp [E, single_apply, eq_comm], by rw [single_mul_apply_of_ne (h := z)]; simp [z.symm]]
  have central (x : ∀ u, ν → Matrix _ _ Qbar) (a b u) : Commute (E a b u) (diagonal fun _ => x u) := Matrix.ext fun _ _ => by simp [E, single_apply]
  have front {f : ∀ u, _ → _} (a : lift (diagonal <| f ·) ∈ 𝔖.adm ν) := comm s a fun _ => by simp [commute_iff_eq, funext_iff]
  have times (f : ∀ u, _ → _) (a) : (diagonal <| f ·) * E a 0 = fun u => single a 0 (f u a) := by ext u x y : 2; rw [Pi.mul_apply]; simp [E, single_apply]; grind
  replace front := front a; rw [← hA] at front
  rw [← same eq, Units.val_mul, mul_assoc, ← front.units_inv_right.eq, ← mul_assoc, Units.val_mul, mul_assoc _ C.1]
  refine mem_of_units 𝒟 (e := fun a b => 𝔖.act (lift (E a b))) (o := 0) (m := l) (fun _ _ _ => by rw [mul (he _ _) (he _ _)]; congr 2; funext u; rw [Pi.mul_apply]; simp [E])
    ((Scene.act_sum _ fun a => he a a).symm.trans (.trans (𝔖.act_congr (B := 1) (ev.mono fun u h => by simp [lift, h, ← map_sum, E, sum_single_one])) 𝔖.act_one))
    (fun _ => by rw [hA]; exact comm (he _ _) a fun _ => by simp [E, ← diagonal_single, commute_iff_eq, Pi.single_apply]) (fun _ _ => by rw [hB]; exact comm (he _ _) b (central _ _ _))
    (fun _ _ => by rw [hC]; exact (comm (he _ _) c' (central _ _ _)).mul_right (comm (he _ _) s (central _ _ _))) cell (fun x => ?_) ?_ ?_
  · rw [hA, mul a (he _ _), times]; simpa using red (fun _ => none) x
  · rw [hB, mul b (he _ _), times]; simpa using red (fun _ => none) l
  · rw [hC, mul c' s, mul (X := _ * _) (adm (mul_mem c' s) fun u h => by rw [Pi.mul_apply, map_mul]; simp [lift, h]) (he _ _)]
    convert red some l using 3; ext u x y : 2; rw [Pi.mul_apply, Pi.mul_apply]; simp [E, single_apply, l, Pi.mul_def (N _ _ _)]

end Arakelov.Eigen
