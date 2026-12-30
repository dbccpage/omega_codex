import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.IwahoriHecke
import Gln.GaussianModel.ArthurParameters.BaseChange.KatoIdentity.Spectrum
import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.Levi

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity.Sign
open Cusp (par rad weyl)
open _root_.ArthurParameters.Spectrum.Induce hiding cut cell act dot conv sum
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan
open GaussianFoundations.Ideles (Place)
open scoped AdeleRing InnerProductSpace
variable {ι ι' n E H : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n)
  (σ : C'.Embedding C) [Field E] [NumberField E] (v : Place E) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {χ : ι → ℂˣ}

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E v
local notation "𝓛" => setting G v
local notation "𝓜" => setting (Chevalley.levi G σ) v
local notation "𝓘" => Setting.I (setting G v)
local notation "𝓙" => Setting.I (setting (Chevalley.levi G σ) v)
local notation "𝐭" => step G (full v)

section
variable {G} {O F : Type} [CommRing O] [Field F] [Algebra O F] [TopologicalSpace F] [IsTopologicalRing F] (L : Setting G O F)

theorem exists_app : ∃ ρ : Hecke L →ₐ[ℂ] Module.End ℂ (G.points F ⧸ L.I → ℂ), ∀ x, ρ (elementT L x) = hop ℂ L.I L.I x := by
  have eq (x y) : (L.ext'.inc x : _ ⧸ L.I.map L.ext'.inc) = L.ext'.inc y ↔ (x : _ ⧸ L.I) = y := by simp only [QuotientGroup.eq, ← map_inv, ← map_mul, Setting.inc_mem, L.mem_I]
  obtain ⟨j, inj, e⟩ : ∃ j : _ ⧸ L.I → _ ⧸ L.I.map L.ext'.inc, j.Injective ∧ ∀ x : G.points F, j x = L.ext'.inc x :=
    ⟨fun p => L.ext'.inc p.out, fun p q h => by simpa using (eq _ _).1 h, by simp [eq]⟩
  have base (x f) : hop ℂ L.I L.I x (f ∘ j) = val L (elementT L x) f ∘ j := funext (QuotientGroup.forall_mk.2 fun g => by
    rw [heckeOperator_apply₂ le_rfl, Function.comp_apply, e, val_heckeT, L.heckeOperator_inc_eq_mean (N := L.I) (F := fun y => f (j (g • y))) le_rfl (by simp [e])
      fun y k m => by rw [QuotientGroup.mk_mul_of_mem _ m]]
    simp only [QuotientGroup.out_eq', Function.comp_apply])
  choose ρ h using fun A => show ∃ B : Module.End ℂ _, ∀ f, B (f ∘ j) = val L A f ∘ j from hecke_induction A (⟨_, base ·⟩)
    (fun _ _ ⟨A, p⟩ ⟨B, q⟩ => ⟨A + B, fun f => congrArg₂ (· + ·) (p f) (q f)⟩) fun c _ ⟨A, p⟩ => ⟨c • A, fun f => congrArg (c • ·) (p f)⟩
  have unique {A B} (p : ∀ f, B (f ∘ j) = val L A f ∘ j) : ρ A = B := LinearMap.ext (inj.surjective_comp_right.forall.2 fun f => (h A f).trans (p f).symm)
  exact ⟨{ toFun := ρ, map_one' := unique fun _ => rfl, map_zero' := unique fun _ => rfl, commutes' _ := unique fun _ => rfl
           map_mul' A B := unique fun f => (congrArg (ρ A) (h B f)).trans (h A _), map_add' A B := unique fun f => congrArg₂ (· + ·) (h A f) (h B f) }, (unique <| base ·)⟩

@[irreducible] def app := (exists_app L).choose

theorem app_heckeT (x) : app L (elementT L x) = hop ℂ L.I L.I x := by unfold app; exact (exists_app L).choose_spec x

theorem app_smul (A f) (g : G.points F) (p) : app L A (f <| g • ·) p = app L A f (g • p) :=
  hecke_induction A (fun x => QuotientGroup.induction_on p (by simp [app_heckeT, heckeOperator_apply₂ le_rfl, mul_smul])) (by simp +contextual) (by simp +contextual)

theorem app_X (μ ν f) : app L (theta L (X μ)) (app L (theta L (X ν)) f) = app L (theta L (X (μ + ν))) f := by simp [X_add]

theorem heckeBasis_linear_eq_weyl (w) : cell₃ L (linear w) = elementT L (weyl G w) := congrArg (elementT L) (Subtype.ext (by simp [affLift, linear, Cusp.coe_weyl]))

end

variable {G v} in
theorem mem_I {x} : x ∈ 𝓘 ↔ x.1 ∈ G.I (disc v) := mem_iwahori G (full v) fun _ => id

theorem exists_conj (w : C.Weyl) (α) {k} {c : K} (m : c ∈ (disc v).pow k) : ∃ d ∈ (disc v).pow k, (weyl G w)⁻¹ * root G α c * weyl G w = root G (w⁻¹ • α) d := by
  obtain ⟨ε, e⟩ := G.lift_mul_x (R := K) (w⁻¹ • α) w
  refine ⟨ε.1 • c, zsmul_mem m _, (mul_assoc ..).trans (inv_mul_eq_of_eq_mul (Subtype.ext ((e _).trans ?_).symm))⟩
  obtain rfl | rfl := Int.units_eq_one_or ε <;> simp [root, weyl]

variable {G v} in
theorem root_mem_of_weyl {Q : Subgroup (G.points K)} (le : 𝓘 ≤ Q) {w} (m : weyl G w ∈ Q) {i} (no : ¬(w⁻¹ • C.simple i).Pos) : root G (-C.simple i) 1 ∈ Q := by
  obtain ⟨d, h, e⟩ := exists_conj G v w (-C.simple i) (k := 0) (c := 1) (mem_pow_iff.2 (by simp))
  rw [← Q.mul_mem_cancel_left (inv_mem m), ← Q.mul_mem_cancel_right m, e]
  exact le (radical_le G _ ((root_mem G).2 (by simpa [no])))

variable {G v} in
theorem mem_I_of_mem {Q : Subgroup (G.points K)} (le : 𝓘 ≤ Q) (out : ∀ i, root G (-C.simple i) 1 ∉ Q) {x} (h : x ∈ G.integral v) (m : x ∈ Q) : x ∈ 𝓘 := by
  obtain ⟨i, p, j, q, e⟩ := G.inCell_pos (disc v) (points_le_scheme _ x.2)
  have zero := G.shift_mul_hyper (disc v) (one_mem _) ((G.mem_integral_hyper v).1 h)
  rw [one_mul, (G.pos_eq_one (disc v) (one_mem _)).2 (one_mem _)] at zero
  have mem {i} (p : i ∈ G.I (disc v)) : ⟨i, G.scheme_eq_points.le p.1⟩ ∈ Q := le (mem_I.2 p)
  exact mem_I.2 ((G.pos_eq_one (disc v) (points_le_scheme _ x.2)).1 (AffWeyl.ext zero (inv_eq_one.1 (Weyl.eq_one_of_pos _ fun k => by_contra fun no => out k
    (root_mem_of_weyl le ((Q.mul_mem_cancel_left (mem p)).1 ((Q.mul_mem_cancel_right (mem q)).1
      (Set.mem_of_eq_of_mem (s := (Q : Set _)) (y := x) (Subtype.ext (by simpa [affLift, zero, weyl] using e.symm)) m))) no)))))

theorem root_notMem (i) : root G (-C.simple i) (1 : K) ∉ 𝓘 := by
  rw [mem_I, root, Chevalley.I, x_mem_group]
  simp [Disc.gauge, (C.A_reg_pos i).not_ge, mem_pow_iff, ← WithZero.exp_zero]

theorem exists_unip (w) {k} (m : k ∈ 𝓘) : ∃ u ∈ unip G v C.reg, k • (↑(weyl G w : G.points K) : _ ⧸ 𝓘) = u • ↑(weyl G w : G.points K) := by
  obtain ⟨u, hu, z, unit, -, u', hu', rfl⟩ := factor C.isRegular_reg m
  obtain ⟨y, e, -⟩ := exists_affTorus G unit
  have p : (weyl G w)⁻¹ * toral G z * weyl G w ∈ 𝓘 := mem_I.2 (Set.mem_of_eq_of_mem ((mul_assoc ..).trans (inv_mul_eq_of_eq_mul
    (by simpa [affLift, e, linear] using! G.affTorus_mul_affLift (disc v) (linear w) y))) (G.affTorus_mem (disc v) (weylAct y w⁻¹)))
  have q := unip_le G (v := v) (ν := -C.reg) (S := (𝓘).comap (MulAut.conj (weyl G w)⁻¹).toMonoidHom) (fun α neg c m => by
    obtain ⟨d, h, e⟩ := exists_conj G v w α (ite_eq_right (show ¬α.Pos from (by simpa using neg : α.wt ⬝ᵥ C.reg < 0).not_gt) ▸ m)
    rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, e]
    exact radical_le G (full v) ((root_mem G).2 (mem_pow_iff.2 ((mem_pow_iff.1 h).trans (WithZero.exp_le_exp.2 (by split_ifs <;> simp)))))) hu'
  exact ⟨u, hu, (QuotientGroup.eq.2 (by simpa [mul_assoc] using mul_mem p (Subgroup.mem_comap.1 q))).symm⟩

theorem ofLevi_root (j) (c : K) : (ofLevi G σ (root _ (-C'.simple j) c)).1 = root G (-C.simple (σ j)) c := Subtype.ext (levi_x G σ j c).2

theorem ofLevi_mem_I {x} (m : x ∈ 𝓙) : (ofLevi G σ x).1 ∈ 𝓘 := by
  have : weyl G 1 ∈ 𝓘 := mem_I.2 (by simpa [affLift] using! G.affLift_one (disc v))
  exact ((𝓘).mul_mem_cancel_left this).1 (((𝓘).mul_mem_cancel_right (inv_mem this)).1 (Cusp.conj_levi_mem G σ (full v) (by simp) m))

theorem toLevi_mem_I {ρ : horo K G σ} (m : ρ.1 ∈ G.integral v) : toLevi K G σ ρ ∈ 𝓙 ↔ ρ.1 ∈ 𝓘 := by
  obtain ⟨u, hu, e, -⟩ := exists_mul_transl G σ v (z := 0) (by simp) ρ
  have h := toLevi_mem G σ v m
  generalize toLevi K G σ ρ = x at e h
  rw [e] at m ⊢
  rw [mul_mem_cancel_right (ofLevi_mem G σ v h), mem_integral_hyper] at m
  rw [(𝓘).mul_mem_cancel_left (radical_le G (full v) ((U_inf_hyper G v).le ⟨hu, m⟩).2)]
  exact ⟨ofLevi_mem_I G σ v, mem_I_of_mem (Q := (𝓘).comap ((horo K G σ).subtype.comp (ofLevi G σ))) (fun _ => ofLevi_mem_I G σ v)
    (fun j m => root_notMem G v (σ j) (ofLevi_root G σ v j 1 ▸ m)) h⟩

theorem pos_of_mem_par {w i j} (p : i ∈ 𝓘) (q : j ∈ 𝓘) (m : i * weyl G w * j ∈ par K G (face σ)) {k} (out : 0 < C.A k ⬝ᵥ face σ) : (w⁻¹ • C.simple k).Pos := by_contra fun no => by
  let Q := (G.group ((disc v).gauge (if 0 ≤ · ⬝ᵥ face σ then 0 else 1) fun _ _ => by simp only [add_dotProduct]; omega)).subgroupOf (G.points K)
  have up {g} (p : g ∈ par K G (face σ)) (q : g ∈ G.integral v) : g ∈ Q := ⟨G.points_le_scheme g.2, fun a b => by
    change _ ∈ (disc v).pow _
    dsimp only
    split_ifs with h
    · exact ((G.mem_integral_hyper v).1 q).2 a b
    simp [(Cusp.mem_par ..).1 p a b (not_le.1 h), show a ≠ b by rintro rfl; simp at h]⟩
  have le : 𝓘 ≤ Q := fun g m => by
    obtain ⟨u, hu, z, -, t, u', hu', rfl⟩ := factor C.isRegular_reg m
    refine mul_mem (mul_mem (up (Cusp.U_le_face G σ hu.1) ((𝓛).le (radical_le G _ hu.2))) (up (Cusp.toral_mem _ _ _) ((𝓛).le t))) (Cusp.mem_gauge_of_U hu'.1 hu'.2 fun μ h => ?_)
    rw [dotProduct_neg] at h; omega
  have := root_mem_of_weyl le ((Q.mul_mem_cancel_left (le p)).1 ((Q.mul_mem_cancel_right (le q)).1
    (up m (mul_mem (mul_mem ((𝓛).le p) ((G.mem_integral_hyper v).2 (G.lift_mem_hyper _ w))) ((𝓛).le q))))) no
  simpa [Disc.gauge, out.not_ge, mem_pow_iff, ← WithZero.exp_zero] using (G.x_mem_group _).1 this

theorem exists_extend {μ ρ j} (p : ρ ∈ horo K G σ) (q : j ∈ G.integral v) (e : 𝐭 μ = ρ * j) : ∃ ν, Function.extend σ ν 0 = μ := by
  have := (global_spec v).1
  obtain ⟨u, hu, f, -⟩ := exists_mul_transl G σ v (z := 0) (by simp) ⟨ρ, p⟩
  obtain ⟨ν, ⟨u', hu', k, hk, h⟩, -⟩ := (G.levi σ).iwasawa _ (global v) C'.isRegular_reg (points_le_scheme _ (toLevi K G σ ⟨ρ, p⟩).2)
  refine ⟨ν, (G.iwasawa _ (global v) C.isRegular_reg (points_le_scheme _ (𝐭 μ).2)).unique ⟨_, mul_mem hu (levi_U G σ hu'), _,
    (𝓛).mem_J.1 (mul_mem (ofLevi_mem G σ v (k := ⟨k, (G.levi σ).scheme_eq_points.le hk.1⟩) ((𝓜).mem_J.2 hk)) q), ?_⟩ ⟨1, one_mem _, 1, one_mem _, by simp [cochar_eq]; rfl⟩⟩
  rw [e, show ρ = _ from f]; simp [coe_ofLevi, h, levi_cochar, mul_assoc]

def Flat (F : G.points K ⧸ 𝓘 → ℂ) : Prop := ∀ u ∈ rad K G (face σ), ∀ y, F (u • y) = F y

def res : (G.points K ⧸ 𝓘 → ℂ) →ₗ[ℂ] _ ⧸ 𝓙 → ℂ := .funLeft ℂ ℂ fun y => ↑(ofLevi G σ y.out).1

@[simp] theorem res_mk (F) (h : (G.levi σ).points K) : res G σ v F h = F ↑(ofLevi G σ h).1 := by
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul 𝓙 h
  exact congrArg F (by simpa only [e, map_mul] using! QuotientGroup.mk_mul_of_mem _ (ofLevi_mem_I G σ v k.2))

theorem commute_face (k : ℤ) (h) : Commute (𝐭 (k • face σ)) (ofLevi G σ h).1 :=
  Subtype.ext (by simpa only [cochar_eq] using! (levi_commute (z := k • face σ) (fun j => by rw [dotProduct_smul, face_zero, smul_zero]) h.2 (full v).ϖ).eq)

theorem exists_dominant_add {ν} (h : ∀ j, 0 ≤ C.A (σ j) ⬝ᵥ ν) : ∃ k : ℤ, C.IsDominant (k • face σ + ν) := let ⟨k, p⟩ := exists_pos_add σ ν; ⟨k, fun i => by
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  obtain ⟨j, rfl⟩ | p := p i
  exacts [by simpa using h j, by omega]⟩

theorem dominant_face (k : ℕ) : C.IsDominant ((k : ℤ) • face σ) := fun i => by rw [dotProduct_smul]; exact mul_nonneg k.cast_nonneg (face_dominant σ i)

variable {G σ v} {F : G.points (v.adicCompletion E) ⧸ (setting G v).I → ℂ}

theorem exists_unip_step {μ} (d : C.IsDominant μ) {k} (m : k ∈ 𝓘) : ∃ u ∈ unip G v C.reg, k • (↑(𝐭 μ) : _ ⧸ 𝓘) = u • ↑(𝐭 μ) :=
  let ⟨u, p, _, q, e⟩ := mul_step (ℓ := full v) d m; ⟨u, p, (congrArg QuotientGroup.mk e).trans (QuotientGroup.mk_mul_of_mem _ q)⟩

namespace Flat
variable (h : Flat G σ v F)
include h

theorem map (A) : Flat G σ v (app 𝓛 A F) := fun u m y => by simp only [← app_smul, h u m]

theorem left {p} (m : p ∈ par K G (face σ)) : Flat G σ v (F <| p • ·) := fun u r y => by simpa [mul_smul] using h _ (Cusp.conj_rad m r) (p • y)

theorem levi (ρ : horo K G σ) (y) : F (ρ.1 • y) = F ((ofLevi G σ (toLevi K G σ ρ)).1 • y) := by
  simpa [mul_smul] using (h _ (Cusp.toLevi_eq_one (ρ := ofLevi G σ (toLevi K G σ ρ) * ρ⁻¹) |>.1 (by simp)) (ρ.1 • y)).symm

theorem res_heckeOperator {x t : G.points K} {y : (G.levi σ).points K} (c : ∀ h, Commute t (ofLevi G σ h).1) (e : t * ofLevi G σ y = x) (o : ∀ k ∈ 𝓘, ∃ u ∈ unip G v C.reg, k • (x : _ ⧸ 𝓘) = u • ↑x) :
    res G σ v (hop ℂ 𝓘 𝓘 x F) = hop ℂ 𝓙 𝓙 y (res G σ v (F <| t • ·)) := funext <| QuotientGroup.forall_mk.2 fun g => by
  let _ : MulAction (horo K G σ) (_ ⧸ 𝓙) := .compHom _ (toLevi K G σ)
  let M := (𝓘).subgroupOf (horo K G σ)
  have down {ρ} (m : ρ ∈ M) : toLevi K G σ ρ ∈ 𝓙 := (toLevi_mem_I G σ v ((𝓛).le m)).2 m
  have : Finitary (_ ⧸ 𝓘) M := ⟨fun p => (Finitary.out (L := 𝓘) p).subset (Set.range_subset_iff.2 fun k => ⟨⟨k.1, k.2⟩, rfl⟩)⟩
  have : Finitary (_ ⧸ 𝓙) M := ⟨fun p => (Finitary.out (L := 𝓙) p).subset (Set.range_subset_iff.2 fun k => ⟨⟨_, down k.2⟩, rfl⟩)⟩
  rw [res_mk, heckeOperator_apply₂ le_rfl, heckeOperator_apply₂ le_rfl, mean_image (M := 𝓘) (L := M) (p := (x : _ ⧸ 𝓘)) id Function.injective_id fun _ =>
      ⟨fun ⟨k, m, e⟩ => let ⟨u, m, f⟩ := o k m; ⟨⟨u, mem_horo_of_U m.1⟩, radical_le G (full v) m.2, f.symm.trans e⟩, fun ⟨k, m⟩ => ⟨k, m⟩⟩,
    mean_image (M := 𝓙) (L := M) (p := (y : _ ⧸ 𝓙)) id Function.injective_id fun _ =>
      ⟨fun ⟨k, m, e⟩ => ⟨_, ofLevi_mem_I G σ v m, (congrArg (· • _) (toLevi_ofLevi k)).trans e⟩, fun ⟨k, m, e⟩ => ⟨_, down m, e⟩⟩]
  refine mean_congr fun ρ _ => .trans ?_ (res_mk G σ v _ (g * (toLevi K G σ ρ * y))).symm
  simpa [← e, mul_assoc, (c _).left_comm, Subgroup.smul_def] using h.levi (ofLevi G σ g * ρ) x

theorem res_X {k : ℤ} {ν} (d : C.IsDominant (k • face σ + Function.extend σ ν 0)) : res G σ v (app 𝓛 (theta 𝓛 (X (k • face σ + Function.extend σ ν 0))) F) =
    (v.asIdeal.absNorm : ℂ) ^ (∑ i, (k • face σ) i) • app 𝓜 (theta 𝓜 (X ν)) (res G σ v (F <| 𝐭 (k • face σ) • ·)) := by
  have : ∑ i, Function.extend σ ν 0 i = ∑ j, ν j := by rw [← one_dotProduct, ← dot_extend, ← one_dotProduct ν]; rfl
  rw [theta_X _ d, theta_X _ fun j => by simpa only [dotProduct_add, dotProduct_smul, face_zero, smul_zero, zero_add, Cusp.dot_levi] using d (σ j)]
  simp only [map_smul, LinearMap.smul_apply, app_heckeT, Pi.add_apply, Finset.sum_add_distrib, this, zpow_add₀ (𝓛).q_ne, mul_smul]
  exact congrArg _ (congrArg _ (h.res_heckeOperator (commute_face G σ v k) ((congrArg _ (Cusp.ofLevi_step G σ (full v) ν)).trans (step_add ..).symm) fun _ => exists_unip_step d))

theorem central (k : ℤ) {p} (m : p ∈ par K G (face σ)) : app 𝓛 (theta 𝓛 (X (k • face σ))) F p = v.asIdeal.absNorm ^ (∑ i, (k • face σ) i) * F ↑(p * 𝐭 (k • face σ)) := by
  have key {F} (h : Flat G σ v F) (k : ℕ) {p} (m : p ∈ par K G (face σ)) := congrFun ((h.left m).res_X (k := k) (ν := 0) (by simpa only [Function.extend_zero, add_zero] using dominant_face σ k)) (1 : (G.levi σ).points K)
  simp only [Function.extend_zero, add_zero, res_mk, X_zero, map_one, app_smul, Module.End.one_apply, Pi.smul_apply _ (res G σ v _), MulAction.Quotient.smul_mk, smul_eq_mul,
    Subgroup.coe_one, mul_one] at key
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact key h k m
  have := key (h.map (theta 𝓛 (X ((-k : ℤ) • face σ)))) k (mul_mem m (Cusp.step_mem G _ (full v) ((-k : ℤ) • face σ)))
  rw [app_X, mul_assoc, ← step_add, neg_smul, add_neg_cancel, neg_add_cancel, X_zero, map_one, map_one, Module.End.one_apply] at this
  rw [neg_smul, this, ← mul_assoc, ← zpow_add₀ (a := (v.asIdeal.absNorm : ℂ)) (𝓛).q_ne]
  simp [step, ← Pi.one_def]

theorem res_extend (ν) : res G σ v (app 𝓛 (theta 𝓛 (X (Function.extend σ ν 0))) F) = app 𝓜 (theta 𝓜 (X ν)) (res G σ v F) := by
  have key {F} (h : Flat G σ v F) {ν} (d : C'.IsDominant ν) : res G σ v (app 𝓛 (theta 𝓛 (X (Function.extend σ ν 0))) F) = app 𝓜 (theta 𝓜 (X ν)) (res G σ v F) := by
    obtain ⟨k, d⟩ := exists_dominant_add σ fun j => (d j).trans (Cusp.dot_levi σ j ν).ge
    have := (h.map (theta 𝓛 (X (-(k • face σ))))).res_X d
    rw [app_X, add_neg_cancel_comm, ← map_smul] at this
    refine this.trans (congrArg _ (funext (QuotientGroup.forall_mk.2 fun g => ?_)))
    rw [Pi.smul_apply, res_mk, MulAction.Quotient.smul_mk, smul_eq_mul, smul_eq_mul, commute_face, ← (h.map _).central k (Cusp.horo_le G σ (ofLevi G σ g).2), app_X]; simp
  obtain ⟨μ, le⟩ := exists_above C' (0 ⊔ (0 - C'.A *ᵥ ν))
  rw [sup_le_iff, sub_le_iff_le_add', ← mulVec_add] at le
  have g := h.map (theta 𝓛 (X (-Function.extend σ μ 0)))
  have := key g le.2
  rw [← app_X 𝓜, ← key g le.1, app_X, app_X, ← add_zero (0 : ι → ℤ), Function.extend_add] at this
  simpa using this

theorem res_ess (j) : res G σ v (app 𝓛 (ess 𝓛 (σ j)) F) = app 𝓜 (ess 𝓜 j) (res G σ v F) := by
  have : (↑(⟨G.N (σ j), G.N_mem _⟩ : G.points K) : _ ⧸ 𝓘) = ↑(weyl G (C.s (σ j)) : G.points K) := by
    obtain ⟨z, e⟩ := G.affineRootSL2_weyl (𝓛).D (Node.aff (.inl (σ j)))
    rw [(𝓛).ext'.injective ((𝓛).refl_eq (σ j)), eq_comm, QuotientGroup.eq, (𝓛).mem_I]
    exact Set.mem_of_eq_of_mem (inv_mul_eq_of_eq_mul (e.trans (by simp [affLift, Node.aff, weyl]))) (G.affTorus_mem (𝓛).D z)
  simpa only [ess_eq, app_heckeT, one_smul] using h.res_heckeOperator (t := 1) (x := ⟨G.N (σ j), G.N_mem _⟩) (y := ⟨_, (G.levi σ).N_mem j⟩) (by simp) (one_mul _) (this ▸ fun _ => exists_unip G v _)

theorem res_eq_zero {μ} (z : ∀ ρ ∈ horo K G σ, F ↑(ρ * 𝐭 μ) = 0) : res G σ v (app 𝓛 (theta 𝓛 (X μ)) F) = 0 := by
  obtain ⟨ν, le⟩ := exists_above C' fun j => -(C.A (σ j) ⬝ᵥ μ)
  obtain ⟨k, d⟩ := exists_dominant_add σ (ν := Function.extend σ ν 0 + μ) fun j => by rw [dotProduct_add, Cusp.dot_levi]; exact neg_le_iff_add_nonneg.1 (le j)
  suffices res G σ v (app 𝓛 (theta 𝓛 (X (k • face σ + (Function.extend σ ν 0 + μ)))) (app 𝓛 (theta 𝓛 (X (-k • face σ))) F)) = 0 by
    rw [app_X, neg_smul, add_neg_cancel_comm, ← app_X, (h.map _).res_extend] at this
    simpa [app_X] using congr(app 𝓜 (theta 𝓜 (X (-ν))) $this)
  refine funext (QuotientGroup.forall_mk.2 fun g => ?_)
  rw [res_mk, theta_X _ d, map_smul, app_heckeT]
  rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  refine mul_eq_zero_of_right _ ((heckeOperator_apply₂ (V := ℂ) (I := 𝓘) (L := 𝓘) le_rfl _ _).trans (mean_const fun i m => ?_))
  obtain ⟨u, hu, e⟩ := exists_unip_step d m
  have m := mul_mem (ofLevi G σ g).2 (mem_horo_of_U (σ := σ) hu.1)
  refine (congrArg (app 𝓛 _ F <| _ • ·) e).trans ((h.central (-k) (p := _ * (u * _))
    (by rw [← mul_assoc]; exact mul_mem (Cusp.horo_le G σ m) (Cusp.step_mem G _ _ _))).trans (mul_eq_zero_of_right _ ?_))
  rw [mul_assoc, mul_assoc, ← step_add, neg_smul, add_neg_cancel_comm, step_add, ← Cusp.ofLevi_step, ← mul_assoc, ← mul_assoc]
  exact z _ (mul_mem m (ofLevi G σ _).2)

end Flat

end ArthurParameters.Change.KatoIdentity.Sign
