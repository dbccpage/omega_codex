import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] {w : List C.Node} {𝔖 : Setup G 𝔊 w}

theorem hasTorus_σ {g z} (p : G.HasTorus (𝔊.disc R) Δ.res g z) : G.HasTorus (𝔊.disc R) Δ.res (𝔊.σ g) (z ^ 𝔊.q) :=
  have ⟨u, m, y, e, f⟩ := p
  ⟨_, (𝔊.maps_σ R).mem_group G m, _, by rw [e, map_mul, Ground.σ, hom_σ.affTorus], fun i => by ext; simp [← f]⟩

theorem coroot_injective {R : Type} [CommRing R] (α : C.Root) {u v : Rˣ} (e : (fun i => u ^ α.co i) = fun i => v ^ α.co i) : u = v := by
  obtain ⟨w, i, rfl⟩ := α.exists_simple
  simpa using congr(char (w.wt (Pi.single i 1)) $e)

namespace Shtuka
variable (x y : Shtuka R 𝔖) {J : Ideal R}

theorem rel_mem (j) : x.rel j ∈ G.scheme _ := mul_mem x.mem.1 (G.chain_mem _ _ _ _)

theorem within_rel (j) : (𝔊.disc R).Within (G.stride * j) (x.rel j) := ((within_of_mem x.mem).mul (G.within_chain ..)).mono (zero_add _).le

theorem step (k) (j : Fin w.length) {z} (p : G.HasTorus (𝔊.disc R) Δ.res (𝔊.σ ((x.rel j)⁻¹ * k * y.rel j)) z)
    (m : 𝔊.σ ((x.rel (j + 1))⁻¹ * k * y.rel (j + 1)) ∈ G.I (𝔊.disc R)) : ∃ (u : Rˣ) (c : R),
    G.HasTorus (𝔊.disc R) Δ.res (𝔊.σ ((x.rel (j + 1))⁻¹ * k * y.rel (j + 1))) (z * fun i => u ^ w[j].aff.root.co i) ∧
      y.moves j ^ 𝔊.q = char w[j].aff.root.wt z * u * x.moves j ^ 𝔊.q ∧ (y.μ j 0 0).res ^ 𝔊.q + c * y.moves j ^ 𝔊.q = u * (x.μ j 0 0).res ^ 𝔊.q := by
  have : 𝔊.σ ((x.rel (j + 1))⁻¹ * k * y.rel (j + 1)) = (G.affineRootSL2 (𝔊.disc R) w[j].aff ((x.μ j).map Δ.σ))⁻¹ * 𝔊.σ ((x.rel j)⁻¹ * k * y.rel j) *
      G.affineRootSL2 (𝔊.disc R) w[j].aff ((y.μ j).map Δ.σ) := by simp [rel, chain_succ, ← hom_σ.generalLinearGroup_map_affineRootSL2, Ground.σ, mul_assoc]
  rw [this] at m ⊢
  obtain ⟨u, c, t, e⟩ := p.step Δ.res_t m
  exact ⟨u, c, t, by simpa [moves] using e⟩

variable {x y}

theorem exists_iso (κ) (last : 𝔊.σ κ * y.rel w.length = x.rel w.length * κ) (mem : ∀ j ≤ w.length, 𝔊.σ ((x.rel j)⁻¹ * 𝔊.σ κ * y.rel j) ∈ G.I (𝔊.disc R))
    (agree : ∃ δ ∈ 𝔖.Γ, 𝔊.map (Ideal.Quotient.mkₐ _ J) y.frame = 𝔊.map (Ideal.Quotient.mkₐ _ J) (𝔊.const R δ * x.frame * κ)) :
    ∃ i : x.Iso y J, i.κ = κ := by
  choose! z t using fun j l => exists_hasTorus Δ.res (mem j l)
  choose u _ h _ using fun j => x.step y _ j (t j j.2.le) (mem _ j.2)
  exact ⟨⟨κ, last, z, t, u, fun j => (t _ j.2).unique Δ.res_t (h j), agree⟩, rfl⟩

theorem Iso.exists_shear (i : x.Iso y J) (j : Fin w.length) : ∃ c, y.moves j ^ 𝔊.q = char w[j].aff.root.wt (i.z j) * i.u j * x.moves j ^ 𝔊.q ∧
    (y.μ j 0 0).res ^ 𝔊.q + c * y.moves j ^ 𝔊.q = i.u j * (x.μ j 0 0).res ^ 𝔊.q := by
  obtain ⟨u, c, t, e⟩ := x.step y _ j (i.torus j j.2.le) (i.torus _ j.2).mem
  obtain rfl := coroot_injective _ (mul_left_cancel ((t.unique Δ.res_t (i.torus _ j.2)).trans (i.succ j)))
  exact ⟨c, e⟩

theorem Iso.moves (i : x.Iso y J) (j : Fin w.length) : y.moves j ^ 𝔊.q = char w[j].aff.root.wt (i.z j) * i.u j * x.moves j ^ 𝔊.q :=
  (i.exists_shear j).elim fun _ => And.left

theorem Iso.char_z (i : x.Iso y J) (μ) {j} (l : j ≤ w.length) :
    char μ (i.z j) = char μ (i.z 0) * ∏ l, i.u l ^ if l < j then μ ⬝ᵥ w[l].aff.root.co else 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [i.succ ⟨j, l⟩, map_mul, char_zpow, ih (by omega), mul_assoc, ← Fintype.prod_ite_eq' ⟨j, l⟩ fun l => i.u l ^ (μ ⬝ᵥ w[l].aff.root.co),
      ← Finset.prod_mul_distrib]
    congr 2; funext k
    obtain h | h | h := lt_trichotomy k.1 j
    exacts [by simp [Fin.ext_iff, h, h.ne, h.le], by simp [Fin.ext_iff, h], by simp [Fin.ext_iff, h.ne', h.not_gt, h.not_ge]]

variable (x)

def torus : ι → Rˣ := (exists_hasTorus Δ.res x.mem).choose

theorem hasTorus : G.HasTorus (𝔊.disc R) Δ.res (𝔊.incl x.h) x.torus := (exists_hasTorus Δ.res x.mem).choose_spec

theorem char_torus (a) : char (G.wt a) x.torus = (x.h a a).res := by
  obtain ⟨c, e, f⟩ := x.hasTorus.entry Δ.res_t a
  rw [← f, (𝔊.disc R).injective e]

theorem torus_congr {T : Type} [CommRing T] [Algebra 𝔊.k T] (a : R →ₐ[𝔊.k] T) (b : S →ₐ[𝔊.k] T) {y : Shtuka S 𝔖}
    (e : x.h.1.map (Δ.map a) = y.h.1.map (Δ.map b)) (μ) : a (char μ x.torus) = b (char μ y.torus) := by
  have : (fun i => Units.map (a.toRingHom : R →* T) (x.torus i)) = fun i => Units.map (b.toRingHom : S →* T) (y.torus i) := G.torus_injective (Units.ext (by
    rw [coe_torus, coe_torus]; congr 1; ext c
    rw [← map_char, ← map_char]; simpa [char_torus] using congr(($e c c).res)))
  exact congr(($((map_char μ ..).trans ((congrArg _ this).trans (map_char ..).symm))).1)

end Shtuka

variable (𝔖) in
def divisor (i : Fin w.length) : Value 𝔖 := fun _ _ _ _ x => x.moves i ^ (𝔊.q - 1) * char w[i].aff.root.wt x.torus

theorem isSection_divisor (j) : IsSection (-meet 𝔊 w j) (divisor 𝔖 j) where
  map a x y e _ := by
    rw [divisor, divisor, map_mul, x.torus_congr a (.id ..) (y := y.toShtuka) (by ext; simp [← e])]; simp [← e]
  congr a b x y _ _ _ _ _ e f _ := by
    have : a (x.moves j) = b (y.moves j) := by simpa [Shtuka.moves] using congr(($(f j j.2) 1 0).res)
    simp only [divisor, map_mul, map_pow, this, x.torus_congr a b e]
  iso {R} _ _ _ x y i _ := by
    have last := i.torus _ le_rfl
    rw [mul_assoc, i.last, inv_mul_cancel_left] at last
    have first := congr(char w[j].aff.root.wt $((hasTorus_σ ((x.hasTorus.inv.mul last).mul y.hasTorus)).unique Δ.res_t
      (z' := i.z 0) (by simpa only [Shtuka.rel, chain_zero, mul_one] using i.torus 0 (Nat.zero_le _))))
    have weight : ∏ l, i.u l ^ (-meet 𝔊 w j) l = ((∏ l, i.u l ^ if l < j.1 then w[j].aff.root.wt ⬝ᵥ w[l].aff.root.co else 0) * i.u j) ^ (𝔊.q - 1) /
        (∏ l, i.u l ^ if l < w.length then w[j].aff.root.wt ⬝ᵥ w[l].aff.root.co else 0) ^ 𝔊.q := by
      rw [show i.u j = ∏ l, i.u l ^ (if j = l then 1 else 0 : ℤ) by simp, ← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← _root_.zpow_add, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, div_eq_mul_inv, ← _root_.zpow_sub, Nat.cast_pred q_pos]
      congr 1
      obtain h | rfl | h := lt_trichotomy j l
      · simp [meet, h, h.ne, h.not_gt, mul_comm]
      · simp [meet]; ring
      · simp [meet, h, h.ne', h.not_gt]; ring
    have : (char w[j].aff.root.wt (i.z j) * i.u j) ^ (𝔊.q - 1) * char w[j].aff.root.wt y.torus ^ 𝔊.q =
        (∏ l, i.u l ^ (-meet 𝔊 w j) l) * char w[j].aff.root.wt x.torus ^ 𝔊.q := by
      rw [map_pow, map_mul, map_mul, map_inv, i.char_z _ le_rfl] at first
      rw [weight, i.char_z _ j.2.le]
      replace first := congrArg Additive.ofMul first
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_inv, ofMul_pow, ← natCast_zsmul, Nat.cast_pred q_pos] at first ⊢
      linear_combination (norm := module) first
    replace := congr(($this).1)
    simp only [Units.val_mul, Units.val_pow_eq_pow_val] at this
    rw [divisor, divisor, mul_pow, pow_right_comm, i.moves]
    linear_combination (x.moves j ^ 𝔊.q) ^ (𝔊.q - 1) * this

end ArthurParameters.Carrier
