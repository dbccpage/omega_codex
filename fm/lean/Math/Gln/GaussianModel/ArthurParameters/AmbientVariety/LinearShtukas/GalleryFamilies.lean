import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.GalleryDeterminant
import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.Shtuka
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.Defs

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ArthurParameters.Carrier

open Matrix Cartan Chevalley Word Ground
open Ambient (Inclusion)
open scoped MatrixGroups

variable {ι n R S T Q : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [CommRing S] [Algebra 𝔊.k S] [CommRing T] [Algebra 𝔊.k T] [CommRing Q] [Algebra 𝔊.k Q] (w : List C.Node) (b : n)

def pad : ℕ := G.stride * w.length + 2
def breadth : ℕ := 2 * (G.stride + 1) * w.length + pad G w

def circuit (j : ℕ) (H : GL n (𝔊.Δ R)) (μ : Gal (𝔊.Δ R)) : 𝔊.Inc n R :=
  (walk G w b μ 0 j).comp (((𝔊.power R fun _ => pad G w).comp (turn H)).comp (walk G w b (μ.map Δ.σ) j w.length))

theorem map_circuit (f : 𝔊.Hom R S) (j H) {μ : Gal (𝔊.Δ R)} {ν : Gal (𝔊.Δ S)} (h : ∀ i < w.length, (μ i).map f.disc = ν i) :
    (circuit G w b j H μ).map f.toRingHom f.comm = circuit G w b j (H.map f.disc) ν := by
  rw [circuit, Ground.map_comp, Ground.map_comp, Ground.map_comp, map_walk G w b f μ fun i l _ => h i l, power_map, map_turn,
    map_walk G w b f (ν := ν.map Δ.σ) _ fun i l _ => by ext; simp [Gal.map, ← h i l, f.disc_σ], circuit]

variable {G w} {𝔖 : Setup G 𝔊 w} [IsReduced R] [IsReduced S] [IsReduced Q] (j : Fin (w.length + 1))

abbrev Setup.reach (𝔖 : Setup G 𝔊 w) : ℕ := 5 * (G.stride * 𝔖.radius)

theorem hom_num {f φ} (M : (𝔊.disc R).Hom (𝔊.disc S) f φ) {l} {g : GL n (𝔊.L R)} (h : (𝔊.disc R).Bounded l g) :
    (((𝔊.disc R).num l g).map f).map (algebraMap _ _) = (𝔊.τ S).1 ^ l • (g.map φ).1 := Matrix.ext fun a b => by
  simpa [M.comm, show φ (𝔊.τ R) = 𝔊.τ S from congr(($M.maps.map_τ).1)] using congr(φ ($(Disc.map_num h) a b))

theorem hom_comp {f φ g ψ} (M : (𝔊.disc R).Hom (𝔊.disc S) f φ) (N : (𝔊.disc S).Hom (𝔊.disc Q) g ψ) : (𝔊.disc R).Hom (𝔊.disc Q) (g.comp f) (ψ.comp φ) :=
  ⟨(congrArg g M.map_t).trans N.map_t, by simp [M.comm, N.comm]⟩

namespace Shtuka

variable (x : Shtuka R 𝔖)

def rewind (j : ℕ) : GL n (𝔊.L R) := x.frame * (x.rel w.length)⁻¹ * x.rel j

def gap : GL n (𝔊.L R) := ((𝔊.disc R).scale (G.depth b))⁻¹ * (x.pos j)⁻¹ * (𝔊.disc R).scale (G.depth b)

def offset : GL n (𝔊.L R) := (𝔊.const R x.near.choose)⁻¹ * x.rewind j * (𝔊.disc R).scale (G.depth b)

theorem rel_within {j} (l : j ≤ w.length) : (𝔊.disc R).Within (G.stride * w.length) (x.rel j) :=
  ((within_of_mem x.mem).mul (G.within_chain _ w x.μ j)).mono (by rw [zero_add]; gcongr)

theorem gap_within : (𝔊.disc R).Within (breadth G w) (x.gap b j) :=
  (((Disc.within_scale G _ b).inv.mul ((within_σ ((x.rel_within j.is_le).inv.mul (x.rel_within le_rfl))).mul (x.rel_within j.is_le)).inv).mul
    (Disc.within_scale G _ b)).mono (by unfold breadth pad; nlinarith)

theorem offset_within : (𝔊.disc R).Within 𝔖.reach (x.offset b j) := by
  have := Nat.mul_le_mul_left G.stride 𝔖.roomy
  have := G.stride_pos
  simpa only [offset, rewind, mul_assoc] using (((x.near.choose_spec.2.mul (x.rel_within le_rfl).inv).mul (x.rel_within j.is_le)).mul
    (Disc.within_scale G _ b)).mono (c' := 𝔖.reach) (by unfold Setup.reach; nlinarith)

theorem spells : Spells (circuit G w b j ((𝔊.disc R).act (G.depth b) (𝔊.incl x.h)⁻¹) x.μ) (G.depth b) (G.depth b) (breadth G w) (x.pos j)⁻¹ := by
  convert (spells_walk G w b x.μ j.1.zero_le j.is_le).comp (((spells_power (e := fun _ => pad G w) (l := pad G w) (by simp)).comp
    (spells_turn ((G.keeps_depth _ b).map_act (inv_mem x.mem)))).comp (spells_walk G w b (x.μ.map Δ.σ) j.is_le le_rfl)) using 1
  · rfl
  · rw [breadth, add_zero, add_comm (pad G w), ← add_assoc, ← mul_add]; congr; omega
  · simp [pos, rel, σ_chain, mul_assoc]

end Shtuka

namespace Family

variable (x : Family R 𝔖) (y : Family S 𝔖)

@[simps] def linear : 𝔊.Linear n (breadth G w) (2 * 𝔖.reach) x.J where
  B := (𝔊.disc R).num (breadth G w) (x.gap b j)
  right := circuit G w b j ((𝔊.disc R).act (G.depth b) (𝔊.incl x.h)⁻¹) x.μ
  eq := let ⟨B, e, h⟩ := x.spells b j; e.trans (congrArg _ (Matrix.map_injective (𝔊.disc R).injective (h.trans (Disc.map_num (x.gap_within b j).1).symm)))
  length := by
    rw [circuit, length_comp, length_comp, length_walk _ _ _ _ j.1.zero_le j.is_le, length_walk _ _ _ _ j.is_le le_rfl, breadth]
    simp [Inclusion.length]; zify [j.is_le]; ring
  dvd := ⟨_, (diag_const _).trans (Disc.num_mul (x.gap_within b j)).symm⟩
  γ := x.near.choose
  G := (𝔊.disc R).num 𝔖.reach (x.offset b j)
  index := 𝔖.reach * Fintype.card n + ∑ a, (G.depth b a).toNat
  det := .of_eq <| (𝔊.disc R).injective <| by
    have r (j : ℕ) : x.rel j ∈ G.scheme _ := mul_mem x.mem.1 (G.chain_mem _ w x.μ j)
    have : ((𝔊.const R x.near.choose)⁻¹ * x.rewind j).1.det = 1 := G.det_eq_one <|
      mul_mem (inv_mem (G.map_mem_scheme _ (G.points_le_scheme x.near.choose_spec.1))) (mul_mem (mul_mem x.scheme (inv_mem (r _))) (r _))
    have e (a : n) : (𝔊.τ R ^ G.depth b a).1 = (𝔊.τ R).1 ^ (G.depth b a).toNat := by rw [depth]; split_ifs <;> simp
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Disc.map_num (x.offset_within b j).1, det_smul, Shtuka.offset, Units.val_mul, det_mul, this]
    simp [Disc.scale, coe_diagGL, e, Finset.prod_pow_eq_pow_sum, pow_add, pow_mul]
  near := ⟨_, (diag_const _).trans (Disc.num_mul (x.offset_within b j)).symm⟩
  frob := by
    have := (Ideal.isRadical_iff_quotient_reduced _).1 x.radical
    have e := x.frob
    suffices ∀ M : Matrix n n (𝔊.Δ R), (M.map (Δ.map (Ideal.Quotient.mkₐ 𝔊.k x.J))).map (algebraMap _ (𝔊.L (R ⧸ x.J))) = 0 → ∀ a b, M a b ∈ 𝔊.ideal x.J by
      apply this; generalize Ideal.Quotient.mkₐ 𝔊.k x.J = π at e
      have k : 𝔊.map π (𝔊.σ (x.offset b j)) = 𝔊.map π (x.offset b j) * 𝔊.map π (x.gap b j) := by
        have s : 𝔊.σ ((𝔊.disc R).scale (G.depth b)) = _ := hom_σ.scale _
        simp only [Shtuka.offset, Shtuka.gap, Shtuka.rewind, Shtuka.pos, map_mul, map_inv, s, σ_const, ← e, Shtuka.ch]; group
      simp only [Matrix.map_sub _ (map_sub _), Matrix.map_mul, hom_num (hom π) (x.offset_within b j).1, hom_num (hom π) (x.gap_within b j).1, sub_eq_zero]
      refine (congrArg (· * _) (hom_num (hom_comp hom_σ (hom π)) (x.offset_within b j).1)).trans ?_
      rw [smul_mul_smul_comm]; refine .trans ?_ (congrArg _ congr(($k).1))
      simp [diag_const, Matrix.map_smul', smul_smul, mul_comm, Ground.map, Ground.σ]
    exact fun M z a b => (𝔊.disc _).injective (congr($z a b).trans (map_zero _).symm)

variable {Γ : Subgroup SL(𝔊.N n, 𝔊.F₀.K)} {x y}

theorem agree {j'} {f : 𝔊.Δ R →+* 𝔊.Δ T} {g : 𝔊.Δ S →+* 𝔊.Δ T} {N : Ideal T} (π : T →ₐ[𝔊.k] Q) (ker : RingHom.ker π ≤ N.radical) {φ ψ}
    (p : (𝔊.disc R).Hom (𝔊.disc Q) ((Δ.map π).comp f) φ) (q : (𝔊.disc S).Hom (𝔊.disc Q) ((Δ.map π).comp g) ψ)
    (p' : ∀ γ : GL n _, (𝔊.const R γ).map φ = 𝔊.const Q γ) (q' : ∀ γ : GL n _, (𝔊.const S γ).map ψ = 𝔊.const Q γ) {δ} (m : ∃ ε ∈ Γ, ε.toGL = toK δ)
    {U : GL n (𝔊.Δ T)} (e : 𝔊.const Q δ * (x.rewind j).map φ * (𝔊.disc Q).scale (G.depth b) =
      (y.rewind (j' : Fin (w.length + 1))).map ψ * (𝔊.disc Q).scale (G.depth b) * 𝔊.incl (U.map (Δ.map π))) :
    Agree N Γ (toK (x.linear b j).γ) (toK (y.linear b j').γ) (toW ((x.linear b j).G.map f)) (toW ((y.linear b j').G.map g)) (toW U.1) := by
  refine agree_of π ker m ?_
  rw [Matrix.map_mul (M := U.1), Matrix.map_mul (L := Matrix.map _ (Δ.map π))]
  refine (congrArg _ (hom_num p (x.offset_within b j).1)).trans (.trans ?_ (congrArg (fun M : Matrix n n (𝔊.L Q) => _ * (M * _)) (hom_num q (y.offset_within b j').1).symm))
  simp only [mul_smul_comm, smul_mul_assoc]
  suffices 𝔊.const Q (δ * x.near.choose) * (x.offset b j).map φ = 𝔊.const Q y.near.choose * ((y.offset b j').map ψ * 𝔊.incl (U.map (Δ.map π))) from
    congrArg _ congr(($this).1)
  simpa only [Shtuka.offset, map_mul, map_inv, p', q', p.scale, q.scale, mul_assoc, mul_inv_cancel_left] using e

theorem iso_of_eq (le : breadth G w ≤ 𝔊.r) (f : R →ₐ[𝔊.k] T) (g : S →ₐ[𝔊.k] T) {N : Ideal T} (rad : N.IsRadical) (l : x.J ≤ N.comap (Hom.of f).toRingHom) (l')
    (h : x.h.1.map (Δ.map f) = y.h.1.map (Δ.map g)) (μ : ∀ j < w.length, (x.μ j).map (Δ.map f) = (y.μ j).map (Δ.map g))
    (e : 𝔊.map ((Ideal.Quotient.mkₐ _ N).comp f) x.frame = 𝔊.map ((Ideal.Quotient.mkₐ _ N).comp g) y.frame) :
    ((x.linear b j).map (.of f) l).Iso Γ ((y.linear b j).map (.of g) l') 1 1 := by
  have one {c} (le : c ≤ 𝔊.r) : (Ground.top (1 : Matrix n n (𝔊.Δ T)) fun _ => c).det = 1 := by simp [Ground.top, layers_mul_layers fun _ => le]
  refine ⟨?_, one le, ?_⟩
  · have key {R : Type} [CommRing R] [Algebra 𝔊.k R] [IsReduced R] (x : Family R 𝔖) (f : R →ₐ[𝔊.k] T) (a c : n) :
        𝔊.t T ^ pad G w * Δ.map f ((𝔊.disc R).act (G.depth b) (𝔊.incl x.h)⁻¹ a c) =
          𝔊.t T ^ (pad G w + (G.depth b c - G.depth b a)).toNat * (x.h.map (Δ.map f))⁻¹ a c := by
      suffices 𝔊.t R ^ pad G w * (𝔊.disc R).act (G.depth b) (𝔊.incl x.h)⁻¹ a c = 𝔊.t R ^ (pad G w + (G.depth b c - G.depth b a)).toNat * x.h⁻¹ a c by
        simpa only [map_mul, map_pow, Δ.map_t] using! congr(Δ.map f $this)
      apply (𝔊.disc R).injective
      have : algebraMap _ _ ((𝔊.disc R).act (G.depth b) (𝔊.incl x.h)⁻¹ a c) = _ := congr($((G.keeps_depth _ b).map_act (inv_mem x.mem)) a c).trans (Disc.scale_apply ..)
      simp only [map_mul, map_pow, this, algebraMap_t, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
      rw [Int.toNat_of_nonneg (by unfold pad depth; omega), _root_.zpow_add, Units.val_mul, mul_assoc]; rfl
    dsimp only [Linear.map, linear]
    rw [map_circuit G w b (.of f) _ _ (ν := y.μ.map (Δ.map g)) μ, map_circuit G w b (.of g) _ _ (ν := y.μ.map (Δ.map g)) fun _ _ => rfl]
    have (H H' : GL n (𝔊.Δ T)) (e : 𝔊.t T ^ pad G w • H.1 = 𝔊.t T ^ pad G w • H'.1) (μ) : (circuit G w b j H μ).Square 1 (circuit G w b j H' μ) 1 1 := by
      have r : pad G w ≤ 𝔊.r := le_of_add_le_right le
      have := square_power (M := 1) (M' := (H' * H⁻¹).1) (fun _ : n => r) (by simpa [-coe_units_inv, diag_const] using congr($e * H⁻¹.1))
      rw [one r, map_one] at this
      simpa using! (Inclusion.Square.refl (walk G w b μ 0 j)).comp ((this.comp (x' := turn H) (y' := turn H') (l := 1)
        (.unit (by simp [-coe_units_inv, -map_mul, ← map_mul]))).comp (.refl (walk G w b (μ.map Δ.σ) j w.length)))
    rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), map_one]
    exact this _ _ (Matrix.ext fun a c => (key x f a c).trans (.trans (by rw [show x.h.map (Δ.map f) = y.h.map (Δ.map g) from Units.ext h]) (key y g a c).symm)) _
  have := (Ideal.isRadical_iff_quotient_reduced _).1 rad
  have ker : RingHom.ker (Ideal.Quotient.mkₐ 𝔊.k N) ≤ N.radical := fun _ m => N.le_radical (Ideal.Quotient.eq_zero_iff_mem.1 m)
  generalize Ideal.Quotient.mkₐ 𝔊.k N = π at e ker
  refine agree b j π ker (φ := L.map (π.comp f)) (ψ := L.map (π.comp g)) (δ := 1) ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ (map_const _) (map_const _) ⟨1, by simp⟩ ?_
  have r {i} (le : i ≤ w.length) : 𝔊.map (π.comp f) (x.rel i) = 𝔊.map (π.comp g) (y.rel i) := by
    simp only [Shtuka.rel, map_mul, ← incl_map, map_chain]; congr 1
    · congr 1; ext a c; simpa using congr(Δ.map π ($h a c))
    · exact G.chain_congr _ fun i l => ⟨rfl, by ext a c; simpa using congr(Δ.map π ($(μ i (by omega)) a c))⟩
  simp only [map_one, one_mul, mul_one, mul_left_inj]
  exact (by simp only [Shtuka.rewind, map_mul, map_inv, e, r le_rfl, r j.is_le] : 𝔊.map (π.comp f) (x.rewind j) = 𝔊.map (π.comp g) (y.rewind j))

variable {y : Family R 𝔖}

theorem twist_right {N} (l) : ((x.linear b j).map (J' := N) (𝔊.frob R) l).right =
    circuit G w b j ((𝔊.disc R).act (G.depth b) (𝔊.σ (𝔊.incl x.h)⁻¹)) (x.μ.map Δ.σ) :=
  (map_circuit G w b (𝔊.frob R) _ _ fun _ _ => rfl).trans (congrArg (circuit G w b j · _) (hom_σ.act b (inv_mem x.mem)))

theorem iso_twist (le : breadth G w ≤ 𝔊.r) {j' κ z u δ} (l : y.J ≤ x.J.comap (𝔊.frob R).toRingHom) (p : G.HasTorus (𝔊.disc R) Δ.res (𝔊.σ κ) z)
    (m : ∃ ε ∈ Γ, ε.toGL = toK δ) (e : 𝔊.map (Ideal.Quotient.mkₐ 𝔊.k x.J) (𝔊.const R δ * y.rewind (j' : Fin (w.length + 1))) =
      𝔊.map (Ideal.Quotient.mkₐ 𝔊.k x.J) (x.rewind j * κ))
    (s : ((y.linear b j').map (𝔊.frob R) l).right.Square (toW ((𝔊.disc R).act (G.depth b) (𝔊.σ κ)).1) (x.linear b j).twist.right
      (toW (((𝔊.disc R).act (G.depth b) (𝔊.σ κ)).map Δ.σ).1) u) :
    ((y.linear b j').map (𝔊.frob R) l).Iso Γ (x.linear b j).twist ((𝔊.disc R).act (G.depth b) (𝔊.σ κ)) u := by
  refine ⟨s, (det_top_act (l := breadth G w) (d' := 0) (G.keeps_depth _ b) p (by simp) fun _ => le).trans (by simp), ?_⟩
  have := (Ideal.isRadical_iff_quotient_reduced _).1 x.radical
  have ker : RingHom.ker (Ideal.Quotient.mkₐ 𝔊.k x.J) ≤ x.J.radical := fun _ m => x.J.le_radical (Ideal.Quotient.eq_zero_iff_mem.1 m)
  generalize Ideal.Quotient.mkₐ 𝔊.k x.J = π at e ker
  have c (γ : GL n _) : 𝔊.map π (𝔊.σ (𝔊.const R γ)) = 𝔊.const _ γ := by simp
  refine agree b j' π ker (hom_comp hom_σ (hom π)) (hom_comp hom_σ (hom π)) c c m ?_
  change _ * 𝔊.map π (𝔊.σ _) * _ = 𝔊.map π (𝔊.σ _) * _ * _
  rw [incl_map, show 𝔊.incl _ = _ from (G.keeps_depth _ b).map_act p.mem]
  simpa [show 𝔊.map π _ = _ from (hom π).scale (G.depth b), ← mul_assoc] using congr(𝔊.σ $e)

theorem torus_σ {g z} (p : G.HasTorus (𝔊.disc R) Δ.res g z) : G.HasTorus (𝔊.disc R) Δ.res (𝔊.σ g) (z ^ 𝔊.q) := by
  obtain ⟨u, m, y, rfl, e⟩ := p
  exact ⟨𝔊.σ u, hom_σ.maps.mem_group G m, _, (map_mul ..).trans (congrArg _ (hom_σ.affTorus G y)), fun i => Units.ext (by simp [← e])⟩

theorem exists_iso (le : breadth G w ≤ 𝔊.r) (sub : ∀ δ ∈ 𝔖.Γ, ∃ ε ∈ Γ, ε.toGL = toK δ) (I : x.Iso y.toShtuka x.J) (l : y.J ≤ x.J.comap (𝔊.frob R).toRingHom) :
    ∃ U, ((y.linear b j).map (𝔊.frob R) l).Iso Γ (x.linear b j).twist U (∏ i, I.u i ^ (G.wallDeg b w[i] * if i.1 < j then 1 else 𝔊.q)).1 := by
  obtain ⟨δ, m, e⟩ := I.agree
  have room : 2 * (G.stride + 1) ≤ 𝔊.r := by have := Nat.mul_le_mul_left G.stride 𝔖.roomy; nlinarith [𝔖.ramified, G.stride_pos]
  have last : 𝔊.σ I.κ = x.rel w.length * I.κ * (y.rel w.length)⁻¹ := eq_mul_inv_of_mul_eq I.last
  refine ⟨_, iso_twist b j le l (I.torus j j.is_le) (sub _ (inv_mem m)) (by simp only [Shtuka.rewind, last, map_mul, map_inv, e]; group) ?_⟩
  rw [twist_right, twist_right, hom_σ.act b (I.torus j j.is_le).mem]
  have p := square_walk b room (μ := y.μ.map Δ.σ) (ν := x.μ.map Δ.σ) I.torus I.succ (by simp [Shtuka.rel, σ_chain, mul_assoc]) j.1.zero_le j.is_le
  have q := square_walk b room (μ := (y.μ.map Δ.σ).map Δ.σ) (ν := (x.μ.map Δ.σ).map Δ.σ) (u := I.u ^ 𝔊.q) (fun l h => torus_σ (I.torus l h))
    (fun l => by rw [I.succ, mul_pow]; congr 1; ext1; simp only [Pi.pow_apply]; group) (by simp [Shtuka.rel, σ_chain, mul_assoc]) j.is_le le_rfl
  have k := G.keeps_depth (𝔊.disc R) b
  refine (congrArg _ ?_).mp (p.comp (((square_act (e := fun _ => pad G w) (l := pad G w) k k (I.torus 0 (by omega)) (by simp)
    fun _ => le_of_add_le_right le).comp (.unit ((map_mul toW ..).symm.trans (.trans (congrArg (toW ∘ Units.val) (?_ : _ * _ = _ * _)) (map_mul toW ..))))).comp q))
  · simp only [sub_self, zero_smul, Finset.sum_const_zero, char_zero, Units.val_one, one_mul, ← Units.val_mul, Finset.prod_filter, ← Finset.prod_mul_distrib]
    congr 2; ext1 i; obtain h | h := lt_or_ge i.1 j
    exacts [by simp [h], by simp [h, h.not_gt, _root_.zpow_mul']]
  · apply (𝔊.disc R).gl_injective
    rw [map_mul, map_mul (GeneralLinearGroup.map _), k.map_act (I.torus 0 (by omega)).mem, k.map_act (σ_mem (inv_mem x.mem)), k.map_act (σ_mem (inv_mem y.mem)),
      k.map_act (σ_mem (I.torus _ le_rfl).mem), mul_assoc (x.rel w.length)⁻¹, I.last]
    simp [Shtuka.rel, mul_assoc]

theorem exists_iso_succ (le : breadth G w ≤ 𝔊.r) (j : Fin w.length) (z : x.moves j = 0) :
    ∃ U u, (x.linear b j.succ).twist.Iso Γ (x.linear b j.castSucc).twist U u := by
  have m : 𝔊.σ (G.affineRootSL2 (𝔊.disc R) w[j].aff (x.μ j)) ∈ G.I (𝔊.disc R) := by
    rw [show 𝔊.σ _ = _ from hom_σ.generalLinearGroup_map_affineRootSL2 G .., affineRootSL2_mem_iwahori_iff]
    obtain ⟨c, e⟩ := (x.μ j 1 0).exists_sub (n := 1) (by simpa [PowerSeries.X_dvd_iff, Shtuka.moves, Δ.res, Δ.trunc_eq] using z)
    simpa using dvd_add ((dvd_pow_self _ (NeZero.ne 𝔊.r)).trans (Δ.dvd_σ _ e)) (dvd_mul_right _ (Δ.σ c))
  have r : x.rel (j + 1) = x.rel j * G.affineRootSL2 (𝔊.disc R) w[j].aff (x.μ j) := by simp [Shtuka.rel, G.chain_succ _ _ _ j.2, mul_assoc]
  generalize G.affineRootSL2 (𝔊.disc R) w[j].aff (x.μ j) = κ at m r
  obtain ⟨z, p⟩ := exists_hasTorus Δ.res m
  have sq {x y : 𝔊.Inc n R} {g h} (l : y.length = x.length) (e : g * x.b = y.b * h) : ∃ u, x.Square g y h u :=
    let ⟨C, Y, k⟩ := y.exists_eq (g.map RamanujanBound.Witt.res * x.X.submatrix id (Fintype.equivOfCardEq l)); ⟨_, e, _, C, Y, rfl, k.symm⟩
  refine ⟨_, (sq ((Linear.length _).trans (Linear.length _).symm) ?_).imp fun u =>
    iso_twist b j.castSucc le (δ := 1) _ p ⟨1, by simp⟩ (by simp [Shtuka.rewind, r, mul_assoc])⟩
  rw [Linear.eq, Linear.eq, ← map_mul, ← map_mul, hom_σ.act b m]
  refine congrArg _ (Matrix.map_injective (𝔊.disc R).injective ?_)
  have k {g} (m : g ∈ G.I (𝔊.disc R)) : ((𝔊.disc R).act (G.depth b) g).1.map (algebraMap _ (𝔊.L R)) = _ := congr($((G.keeps_depth _ b).map_act m).1)
  simp only [Matrix.map_mul, k m, k (hom_σ.maps.mem_group G m), Linear.map_B, linear_B, Hom.disc_frob, hom_num hom_σ (x.gap_within b _).1,
    mul_smul_comm, smul_mul_assoc, ← Units.val_mul]
  congr 2; simp [Shtuka.gap, Shtuka.pos, r, hom_σ.scale, Ground.σ, mul_assoc]

end Family

end ArthurParameters.Carrier
