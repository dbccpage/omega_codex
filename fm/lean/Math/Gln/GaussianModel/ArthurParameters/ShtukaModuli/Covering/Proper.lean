import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Covering.Ball

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open RamanujanBound Variety

theorem over_of_map {J : Type} (f : J → R →+* S) (inj : ∀ r, (∀ j, f j r = 0) → r = 0) {u} {m : Gal R} (h : ∀ j, Over G 𝔊 u w (m.map (f j))) :
    Over G 𝔊 u w m := by
  simp only [Over, map_chamber, ← map_frob] at h ⊢
  refine ⟨MulMemClass.mul_mem (inv_mem (G.chamber_mem _ _ _)) (G.chamber_mem _ _ _), fun a b => Loop.mem_pow.2 fun i l => inj _ fun j => ?_⟩
  replace h := h j
  rw [← G.map_chamber _ _ (f j), ← G.map_chamber _ _ (f j), ← map_inv, ← map_mul] at h
  generalize _ * G.chamber (u ++ w) m u.length = g at h ⊢
  rw [← Loop.coeff_map, ← Loop.mem_pow.1 (h.2 a b) i l]
  congr 1; simp [one_apply]

theorem Over.congr {u} {m m' : Gal R} (h : Over G 𝔊 u w m) (e : ∀ j < u.length + w.length, m' j = m j) : Over G 𝔊 u w m' := by
  rwa [Over, G.chamber_congr (m := m') fun j l => ⟨rfl, e j l⟩, G.chamber_congr (m := m') fun j l => ⟨rfl, e j (by omega)⟩]

variable (𝔊) in
theorem exists_finiteType (m : Gal R) (N : ℕ) : ∃ (B : Subalgebra 𝔊.k R) (m' : Gal B), Algebra.FiniteType 𝔊.k B ∧ (∀ j < N, m'.map (B.val : B →+* R) j = m j) ∧
    ∀ V : Subalgebra 𝔊.k R, (∀ j a b, m j a b ∈ V) → B ≤ V :=
  ⟨Algebra.adjoin _ (.range fun p : Fin N × Fin 2 × Fin 2 => m p.1 p.2.1 p.2.2),
    fun j => if l : j < N then ⟨of fun a b => ⟨_, Algebra.subset_adjoin ⟨(⟨j, l⟩, a, b), rfl⟩⟩, (det_fin_two _).trans (Subtype.ext (SL2.det_eq (m j)))⟩ else 1,
    .adjoin_of_finite (Set.finite_range _), fun j l => by ext; simp [l], fun _ h => Algebra.adjoin_le (Set.range_subset_iff.2 fun _ => h ..)⟩

namespace Ball
variable (b : Ball 𝔖)

def paths : Set (Path 𝔊.k 𝔖) := {z | ∃ (m : _) (h : Over G 𝔊 b.u w m), (b.path h).Moves 1 z}

theorem path_mem {m} (h : Over G 𝔊 b.u w m) : b.path h ∈ b.paths := ⟨m, h, fun _ _ => by simp⟩

def degree : (Fin w.length → ℤ) →+ Fin (b.u ++ w).length → ℤ :=
  (plain ((ι → ℤ) × ℤ) _).comp (.mk' (fun e => ∑ j, (𝔊.q * e j) • (Pi.single (b.u.length + j) 1, 0)) fun _ _ => by
    simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib])

theorem value_same {e f} (p : IsSection e f) {m m' : Gal R} (h : Over G 𝔊 b.u w m) (h' : Over G 𝔊 b.u w m') {χ}
    (same : (G.tower (b.u ++ w) ℤ).Same (b.u ++ w).length (Word.scale (fun j a => plain _ _ ((G.tower (b.u ++ w) ℤ).γ j a)) χ m) m') :
    f (b.path h').family = χ (b.degree e) * f (b.path h).family := b.value_eq p h h' (χ.compAddMonoidHom (plain _ _)) fun j l => by
  convert (G.same_iff le_rfl).1 same (b.u.length + j) (by simpa) using 3
  have e (g : _) : plain ((ι → ℤ) × ℤ) (b.u ++ w).length (0, g) = 0 := rfl
  rw [show Word.scale _ χ m = Word.scale (degrees (slope (b.u ++ w))) (χ.compAddMonoidHom (plain _ _)) m from
      funext fun j => by simp only [Word.scale, AddChar.compAddMonoidHom_apply, map_neg]; rfl,
    G.chamber_scale, show shiftAt _ _ 0 = 1 by ext; simp [shiftAt, charDeg, ← Pi.zero_def, e]]
  simp only [map_one, inv_one, one_mul, mul_left_inj]
  ext; simp [e]

theorem isProper (E : Embedding 𝔖) : Germs.IsProper E.germ b.paths := by
  have family {A : Type} [CommRing A] [Algebra 𝔊.k A] [IsReduced A] (fin : Algebra.FiniteType 𝔊.k A) {m : Gal A} (h : Over G 𝔊 b.u w m) :
      Germs.IsFamily E.germ b.paths (E.eval (b.path h).deform) := ⟨fin, fun a => ⟨(b.path h).map a, b.map_path h a ▸ b.path_mem _, fun f =>
    (E.eval_map (MvPowerSeries.mapAlgHom a) (fun _ _ p => p.deform_map _ a) f).symm⟩⟩
  let J := {m : Gal 𝔊.k // Over G 𝔊 b.u w m}
  obtain ⟨A, m, fin, e, -⟩ := exists_finiteType 𝔊 (R := J → 𝔊.k)
    (fun j => ⟨of fun a b m => m.1 j a b, (det_fin_two _).trans (funext fun m => SL2.det_eq (m.1 j))⟩) (b.u.length + w.length)
  let ev (x : J) := (Pi.evalAlgHom 𝔊.k _ x).comp A.val
  replace e (x : J) (j) (l : j < b.u.length + w.length) : m.map (ev x : A →+* 𝔊.k) j = x.1 j := by ext a b; exact congr(($(e j l)).1 a b x)
  have : IsReduced A := isReduced_of_injective A.val Subtype.val_injective
  have h : Over G 𝔊 b.u w m := over_of_map (fun x => (ev x : A →+* 𝔊.k)) (fun _ h => Subtype.ext (funext h)) fun x => x.2.congr (e x)
  refine ⟨A, _, _, _, family fin h, fun z ⟨x, o, p⟩ => ⟨ev ⟨x, o⟩, fun s => ?_⟩, fun Ω _ _ α V const => ?_⟩
  · obtain ⟨χ, q⟩ := E.exists_scale (one_mem _) p
    obtain ⟨ψ, r⟩ := (G.sameChambers_iff (k := ℤ) (w := b.u ++ w) (m := x) (m' := m.map (ev ⟨x, o⟩ : A →+* 𝔊.k)) le_rfl).1 fun j l => by
      rw [G.chamber_congr (m := m.map _) fun i l' => ⟨rfl, e _ i (by simp at l; omega)⟩]; simp
    rw [E.constantCoeff_eval, ← (E.isSection s).path_map, b.map_path, b.value_same (E.isSection s) o _ r, Coords.mem_pt _ s.mem,
      show (E.germ z).coords.eval _ = _ from E.constantCoeff_eval z _, q, (χ.val_isUnit _).mul_right_eq_zero, (ψ.val_isUnit _).mul_right_eq_zero]
  obtain ⟨c, r⟩ := G.exists_steps (loop Ω) (b.u ++ w) (fun c : SL(2, V) => (c.map V.subtype).map PowerSeries.C) (fun m => by
    simp only [Loop.t_dvd, map_sub, map_mul]
    generalize (m 1 0).constantCoeff = y, (m 0 0).constantCoeff = x
    obtain rfl | ne := eq_or_ne y 0
    · exact ⟨1, by simp⟩
    by_cases h : x / y ∈ V
    · exact ⟨SL2.upper ⟨_, h⟩ * SL2.weyl, by simp [ne]⟩
    have ne : x ≠ 0 := by rintro rfl; simp at h
    exact ⟨SL2.lower ⟨_, (V.mem_or_inv_mem _).resolve_left h⟩, by simp [ne]⟩) ((m.map (α : A →+* Ω)).map PowerSeries.C) 1 (one_mem _)
  obtain ⟨B, m', fin, e, le⟩ := exists_finiteType 𝔊 (Gal.map V.subtype c) (b.u.length + w.length)
  have same : G.SameChambers (b.u ++ w) (m.map (α : A →+* Ω)) (m'.map B.val) (b.u ++ w).length := fun j l => by
    rw [G.chamber_congr (m := m'.map _) fun i l' => ⟨rfl, e i (by simp at l; omega)⟩, chamber_eq_chain, chamber_eq_chain]
    simpa using! inv_mem (r j l)
  have h' : Over G 𝔊 b.u w m' := over_of_map (fun _ : Unit => (B.val : B →+* Ω)) (fun _ h => Subtype.ext (h ())) fun _ => by
    simpa [Over, mul_assoc] using MulMemClass.mul_mem (MulMemClass.mul_mem (s := G.I _) (inv_mem ((Loop.maps (frob 𝔊)).mem_group G (same _ le_rfl)))
      (h.map (α : A →+* Ω))) (same b.u.length (by simp))
  obtain ⟨χ, r⟩ := (G.sameChambers_iff (k := ℤ) le_rfl).1 same
  refine ⟨B, _, χ.compAddMonoidHom (b.degree.comp E.weight), le ⟨V.toSubsemiring, const⟩ fun j a b => (c j a b).2, family fin h', fun s => ?_⟩
  rw [E.constantCoeff_eval, E.constantCoeff_eval, ← B.val_apply, ← (E.isSection s).path_map, ← (E.isSection s).path_map, b.map_path, b.map_path]
  exact b.value_same (E.isSection s) _ _ r

end Ball

variable (G w) in
theorem exists_specialise : ∃ N, ∀ (𝔊 : Ground) (𝔖 : Setup G 𝔊 w), N ≤ 𝔖.radius → ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra 𝔊.k R] (x : Path R 𝔖) (e f),
    IsSection e f → f x.family ≠ 0 → ∃ z : Path 𝔊.k 𝔖, f z.family ≠ 0 ∧ ∀ j < w.length, x.moves j = 0 → z.moves j = 0 := by
  obtain ⟨N, joined⟩ := G.exists_joined (G.stride * w.length * G.spread)
  refine ⟨N + w.length, fun 𝔊 𝔖 le R _ _ _ x e f p ne => ?_⟩
  obtain ⟨Ω, _, _, _, a, inj⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra 𝔊.k Ω) (a : R →ₐ[𝔊.k] Ω), Function.Injective a :=
    ⟨AlgebraicClosure (FractionRing R), _, inferInstance, _, (IsScalarTower.toAlgHom _ (FractionRing R) _).comp (IsScalarTower.toAlgHom ..),
      (algebraMap (FractionRing R) _).injective.comp (IsFractionRing.injective R _)⟩
  have := charP_of_injective_algebraMap (algebraMap 𝔊.k Ω).injective 𝔊.p
  replace ne : f (x.map a).family ≠ 0 := p.path_map x a ▸ (map_ne_zero_iff a inj).2 ne
  have zero (j) (h : x.moves j = 0) : (x.map a).moves j = 0 := by simp [h]
  generalize x.map a = y at ne zero
  obtain ⟨γ, mem, g, eq, q⟩ := (𝔊.isFrobenius Ω).exists_near G y.scheme (k := G.stride * w.length)
    (by simpa [eq_inv_mul_of_mul_eq y.frob] using! (y.within_rel w.length).2)
  obtain ⟨u, μ, l, h⟩ : G.Joined (𝔊.disc Ω) (N + w.length) (𝔊.const _ γ) (y.ch 0) :=
    .trans (g := y.frame) (by simpa [eq] using! (joined _ _ _ g ((mul_mem_cancel_left (const_mem mem)).1 (eq ▸ y.scheme :)) q).mul (𝔊.const _ γ))
      (.symm ⟨w, y.μ, le_rfl, by rw [← y.ch_eq, y.frob]; simp⟩)
  obtain ⟨b, rfl, rfl⟩ : ∃ b : Ball 𝔖, b.γ = γ ∧ b.u = u := ⟨⟨γ, mem, u, by omega⟩, rfl, rfl⟩
  obtain ⟨m, o, h⟩ := b.exists_gallery y h
  obtain ⟨B, m', _, same, -⟩ := exists_finiteType 𝔊 m (b.u.length + w.length)
  have o' : Over G 𝔊 b.u w m' := over_of_map (fun _ : Unit => (B.val : B →+* Ω)) (fun _ h => Subtype.ext (h ())) fun _ => o.congr same
  obtain ⟨i⟩ := Path.nonempty_iso (y := (b.path o').map B.val) (z := y) (one_mem _) fun j l => by
    rw [b.map_path, b.path_chamber, map_one, one_mul, Ball.ch, G.chain_congr _ (μ := teich 𝔊 ((m'.map (B.val : B →+* Ω)).map (frob 𝔊))) (μ' := teich 𝔊 (m.map (frob 𝔊))) fun i _ =>
      ⟨rfl, congrArg (fun c : SL(2, Ω) => teich 𝔊 (fun _ => c.map (frob 𝔊)) 0) (same i (by omega))⟩]
    exact h j l
  generalize b.path o' = z at i
  obtain ⟨c, no⟩ : ∃ c : B →ₐ[𝔊.k] 𝔊.k, c (f z.family) ≠ c 0 := not_forall.1 fun h => ne <| by
    simpa [p.path_map, Germs.Model.ext_points h, q_pos.ne'] using p.iso (x := (z.map B.val).family) (y := y.family) i rfl
  refine ⟨z.map c, by simpa [p.path_map] using no, fun j l h => ?_⟩
  have : z.moves j = 0 := by simpa [zero j h, q_pos.ne'] using i.moves ⟨j, l⟩
  simp [this]

end ArthurParameters.Carrier
