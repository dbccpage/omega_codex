import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Evaluation
noncomputable section
open Filter Topology
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)
namespace ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition.Cells
open C.Rec Loc
variable {N : ℕ} (i k : Fin N)

section
variable {B : Type} [CommRing B]
def rowOp (a : Fin N → B) : Matrix (Fin N) (Fin N) B := 1 + .vecMulVec a (Pi.single i 1)
def colOp (b : Fin N → B) : Matrix (Fin N) (Fin N) B := 1 + .vecMulVec (Pi.single k 1) b
variable (a b : Fin N → B) (x : Matrix (Fin N) (Fin N) B)
theorem rowOp_apply (r s) : rowOp i a r s = (if r = s then 1 else 0) + if s = i then a r else 0 := by
  simp [rowOp, Matrix.vecMulVec_apply, Matrix.one_apply, Pi.single_apply]
theorem colOp_apply (r s) : colOp k b r s = (if r = s then 1 else 0) + if r = k then b s else 0 := by
  simp [colOp, Matrix.vecMulVec_apply, Matrix.one_apply, Pi.single_apply]
theorem rowOp_mul (r s) : (rowOp i a * x) r s = x r s + a r * x i s := by simp [Matrix.mul_apply, rowOp_apply, add_mul, Finset.sum_add_distrib]
theorem mul_colOp (r s) : (x * colOp k b) r s = x r s + x r k * b s := by simp [Matrix.mul_apply, colOp_apply, mul_add, Finset.sum_add_distrib]
theorem map_rowOp {A : Type} [CommRing A] (f : B →+* A) : (rowOp i a).map f = rowOp i fun r => f (a r) := by ext; simp [rowOp_apply, apply_ite f]
theorem map_colOp {A : Type} [CommRing A] (f : B →+* A) : (colOp k b).map f = colOp k fun r => f (b r) := by ext; simp [colOp_apply, apply_ite f]
def minor (r s : Fin N) : B := x i k * x r s - x r k * x i s

variable {i k x} in
theorem det_eq_of_chio_minors [IsDomain B] {y : Matrix (Fin N) (Fin N) B} (h0 : x i k ≠ 0) (e : y i k = x i k) (h : ∀ r s, minor i k y r s = minor i k x r s) :
    y.det = x.det := by
  obtain ⟨L, _, f, hf⟩ : ∃ (L : Type) (_ : Field L) (f : B →+* L), Function.Injective f := ⟨FractionRing B, _, _, IsFractionRing.injective B _⟩
  have : f.mapMatrix y = rowOp i (fun r => f (y r k - x r k) / f (x i k)) * f.mapMatrix x * colOp k fun s => f (y i s - x i s) / f (x i k) := by
    ext r s
    have := (map_ne_zero_iff f hf).2 h0
    have := congrArg f (h r s)
    simp only [minor, e, mul_colOp, rowOp_mul, RingHom.mapMatrix_apply, Matrix.map_apply, map_sub, map_mul] at this ⊢
    field_simp; linear_combination this
  apply hf
  rw [f.map_det, f.map_det, this]
  simp only [Matrix.det_mul, rowOp, colOp, Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [e]

abbrev CellParameterIndex : Type := {r // r < i} ⊕ {s // k < s}
def up (t : CellParameterIndex i k → B) (r : Fin N) : B := if h : r < i then t (.inl ⟨r, h⟩) else 0
def after (t : CellParameterIndex i k → B) (s : Fin N) : B := if h : k < s then t (.inr ⟨s, h⟩) else 0
variable (B) in
theorem exists_unip : ∃ G H : AddChar (CellParameterIndex i k → B) (GL (Fin N) B), (∀ t, (G t).1 = rowOp i (up i k t)) ∧ ∀ t, (H t).1 = colOp k (after i k t) := by
  have key (f : (CellParameterIndex i k → B) → Matrix (Fin N) (Fin N) B) (h0 : f 0 = 1) (h : ∀ a b, f (a + b) = f a * f b) :
      ∃ G : AddChar (CellParameterIndex i k → B) (GL (Fin N) B), ∀ t, (G t).1 = f t :=
    ⟨AddChar.toMonoidHomEquiv.symm (AddChar.mk f h0 h).toMonoidHom.toHomUnits, fun _ => rfl⟩
  refine exists_and_exists_comm.1 ⟨key _ ?_ fun _ _ => ?_, key _ ?_ fun _ _ => ?_⟩ <;> ext r s <;>
    simp only [rowOp_mul, mul_colOp, rowOp_apply, colOp_apply, up, after, Matrix.one_apply, Pi.add_apply, Pi.zero_apply, lt_irrefl, dite_false] <;> grind

variable {i k x} (lt : k < i) (z : ∀ r s, s < r ∧ (s < k ∨ s = k ∧ i < r) → x r s = 0)
include lt z
theorem cross {y : Matrix (Fin N) (Fin N) B} (z' : ∀ r s, s < r ∧ (s < k ∨ s = k ∧ i < r) → y r s = 0) (e : y i k = x i k) :
    (∀ r, i ≤ r → y r k = x r k) ∧ ∀ s, s ≤ k → y i s = x i s := by
  constructor <;> intro r l <;> obtain rfl | l := l.eq_or_lt <;> first | exact e | rw [z _ _ (by omega), z' _ _ (by omega)]

theorem exists_mat [IsDomain B] (ne : x i k ≠ 0) {K : Type} [Field K] [Algebra K B] (W : Submodule K B) (hx : ∀ r s, x r s ∈ W) (v : CellParameterIndex i k → B) (hv : ∀ j, v j ∈ W)
    (dv : ∀ r s, ∃ ρ ∈ W, v (.inl r) * v (.inr s) - x r k * x i s = x i k * ρ) : ∃ y : Matrix (Fin N) (Fin N) B, (∀ r s, y r s ∈ W) ∧
      (∀ r s, s < r ∧ (s < k ∨ s = k ∧ i < r) → y r s = 0) ∧ y i k = x i k ∧ (∀ r s, minor i k y r s = minor i k x r s) ∧
      ∀ j : CellParameterIndex i k, y (j.elim (·.1) fun _ => i) (j.elim (fun _ => k) (·.1)) = v j := by
  let a (r) := if h : r < i then v (.inl ⟨r, h⟩) else x r k
  let b (s) := if h : k < s then v (.inr ⟨s, h⟩) else x i s
  have ai : a i = x i k := dif_neg (lt_irrefl _)
  have bk : b k = x i k := dif_neg (lt_irrefl _)
  have out (r s) (h : i < r ∨ s < k) : a r * b s - x r k * x i s = 0 := by
    obtain h | h := h
    · simp [a, h.not_gt, z r k (by omega)]
    · simp [b, h.not_gt, z i s (by omega)]
  have (r s : Fin N) : ∃ ρ ∈ W, a r * b s - x r k * x i s = x i k * ρ := by
    obtain h | h | h | h : (i < r ∨ s < k) ∨ r = i ∨ s = k ∨ r < i ∧ k < s := by omega
    · exact ⟨0, W.zero_mem, by rw [out r s h, mul_zero]⟩
    · exact ⟨b s - x i s, W.sub_mem (by simp only [b]; split_ifs; exacts [hv _, hx _ _]) (hx _ _), by rw [h, ai]; ring⟩
    · exact ⟨a r - x r k, W.sub_mem (by simp only [a]; split_ifs; exacts [hv _, hx _ _]) (hx _ _), by rw [h, bk]; ring⟩
    · simpa [a, b, h] using dv ⟨r, h.1⟩ ⟨s, h.2⟩
  choose ρ w e using this
  have col (r) : x r k + ρ r k = a r := mul_left_cancel₀ ne (by linear_combination a r * bk - e r k)
  have row (s) : x i s + ρ i s = b s := mul_left_cancel₀ ne (by linear_combination b s * ai - e i s)
  refine ⟨.of fun r s => x r s + ρ r s, fun r s => W.add_mem (hx r s) (w r s), fun r s h => ?_, (col i).trans ai, fun r s => ?_, ?_⟩
  · simpa [e, ne, z r s h] using out r s (by omega)
  · simp only [minor, Matrix.of_apply, col, row, ai, bk]; linear_combination -e r s
  · rintro (j | j); exacts [(col _).trans (dif_pos j.2), (row _).trans (dif_pos j.2)]
end

variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F}
  {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] {Ω : Geo p} (𝔅 : FarguesFontaineRing Λ) {Z : Set (Pt p R)}

theorem cond_and {P Q} (a : ClosedCond Z P) (b : ClosedCond Z Q) : ClosedCond Z fun Ω φ => P Ω φ ∧ Q Ω φ :=
  let ⟨_, a, h⟩ := a; let ⟨_, b, k⟩ := b; ⟨_, a.inter b, fun Ω φ m => (h Ω φ m).and (k Ω φ m)⟩
theorem cond_all {I : Type} {P : I → _} (a : ∀ j, ClosedCond Z (P j)) : ClosedCond Z fun Ω φ => ∀ j, P j Ω φ := by
  choose A c h using a
  exact ⟨_, isClosed_iInter c, fun Ω φ m => Set.mem_iInter.trans (forall_congr' (h · Ω φ m))⟩
theorem cond_eq (f g : S →ₐ[ℂ_[p]] R) : ClosedCond Z fun _ φ => φ.comp f = φ.comp g := by
  simp only [AlgHom.ext_iff]
  exact cond_all fun s => ⟨{x | x (f s - g s) = 0}, isClosed_eq (by fun_prop) continuous_const, by simp [sub_eq_zero]⟩
theorem cond_poly {J : Type} (x : J → Hol (EntryDisc F) →ₐ[ℂ_[p]] R) (h : ∀ j, Set.MapsTo (Pt.comap (x j)) Z (spec _)) (P Q : MvPolynomial J K) :
    ClosedCond Z fun _ φ => P.aeval (fun j => 𝔅.ent (φ.comp (x j))) = Q.aeval fun j => 𝔅.ent (φ.comp (x j)) := by
  obtain ⟨n, c, e⟩ := 𝔅.cont R Empty J Empty.elim x ((P - Q).rename .inr) Z (·.elim) h
  obtain ⟨A, a, q⟩ := continuousOn_iff_isClosed.1 c {0} isClosed_singleton
  exact ⟨A, a, fun Ω φ m => by simpa [m, e Ω φ m, MvPolynomial.aeval_rename, sub_eq_zero] using Set.ext_iff.1 q.symm (.of φ)⟩
theorem isClosed_van (P : Fin N → Fin N → Prop) : IsClosed (Van F P) := by
  simp only [Van, Set.setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const

structure Data (act : GL (Fin N) K → GL (Fin N) K → R →ₐ[ℂ_[p]] R) (pr : Hol (MatrixDisc F N) →ₐ[ℂ_[p]] R) (par : S →ₐ[ℂ_[p]] R) (Z : Set (Pt p R)) : Prop where
  space : IsSpace Z
  one : act 1 1 = .id _ _
  comp : ∀ g h g' h', (act g h).comp (act g' h') = act (g' * g) (h * h')
  maps : Set.MapsTo (Pt.comap pr) Z (spec _)
  stable : ∀ g h, Set.MapsTo (Pt.comap (act g h)) Z Z
  fix : ∀ g h, (act g h).comp par = par
  cont : ∀ V ⊆ Z, IsCompact V → ∀ s, ∀ ε > 0, ∀ᶠ γ : GL (Fin N) K × GL (Fin N) K in 𝓝 1, ∀ x ∈ V, x (act γ.1⁻¹ γ.2 s - s) < ε
  zero : ∀ {Ω : Geo p} {φ : R →ₐ[ℂ_[p]] Ω}, .of φ ∈ Z → ∀ r s, 𝔅.mat (φ.comp pr) r s = 0 ↔ ∀ b, φ (pr (Hol.coord _ (b, r, s) 1)) = 0
  mat : ∀ {Ω : Geo p} {φ : R →ₐ[ℂ_[p]] Ω}, .of φ ∈ Z → ∀ g h,
    𝔅.mat ((φ.comp (act g h)).comp pr) = g.1.map (algebraMap K (𝔅.B Ω)) * 𝔅.mat (φ.comp pr) * h.1.map (algebraMap K (𝔅.B Ω))
  inj : ∀ {Ω : Geo p} {φ ψ : R →ₐ[ℂ_[p]] Ω}, .of φ ∈ Z → .of ψ ∈ Z → 𝔅.mat (φ.comp pr) = 𝔅.mat (ψ.comp pr) → φ.comp par = ψ.comp par → φ = ψ
  lift : ∀ {Ω : Geo p} {φ : R →ₐ[ℂ_[p]] Ω}, .of φ ∈ Z → ∀ x : Matrix (Fin N) (Fin N) (𝔅.B Ω), (∀ r s, x r s ∈ 𝔅.W Ω ^ F.a) →
    x.det = (𝔅.mat (φ.comp pr)).det → ∃ ψ : R →ₐ[ℂ_[p]] Ω, .of ψ ∈ Z ∧ ψ.comp par = φ.comp par ∧ 𝔅.mat (ψ.comp pr) = x
  bdd : ∀ V ⊆ Z, IsCompact V → ∀ M : ℝ, ∃ V' ⊆ Z, IsCompact V' ∧ ∀ {Ω : Geo p} {φ ψ : R →ₐ[ℂ_[p]] Ω}, .of φ ∈ V → .of ψ ∈ Z →
    ψ.comp par = φ.comp par → (𝔅.mat (ψ.comp pr)).det = (𝔅.mat (φ.comp pr)).det → (∀ r s, ‖𝔅.mat (ψ.comp pr) r s‖ ≤ M) → .of ψ ∈ V'

local instance : IsDomain (𝔅.B Ω) := have := NormOneClass.nontrivial (G := 𝔅.B Ω); NoZeroDivisors.to_isDomain _

variable {𝔅} {act : GL (Fin N) K → GL (Fin N) K → R →ₐ[ℂ_[p]] R} {pr : Hol (MatrixDisc F N) →ₐ[ℂ_[p]] R} {par : S →ₐ[ℂ_[p]] R} {φ ψ : R →ₐ[ℂ_[p]] Ω}
theorem ent_eq (r s) : 𝔅.ent (φ.comp (pr.comp (entry F r s))) = 𝔅.mat (φ.comp pr) r s := (rfl)

namespace Data
variable (D : Data 𝔅 act pr par Z) {P : Fin N → Fin N → Prop} {g h : GL (Fin N) K}
include D
theorem ent_maps (r s) : Set.MapsTo (Pt.comap (pr.comp (entry F r s))) Z (spec _) := fun _ h => mapsTo_entry r s (D.maps h)
theorem mem (m : .of φ ∈ Z) (r s) : 𝔅.mat (φ.comp pr) r s ∈ 𝔅.W Ω ^ F.a := (𝔅.isSec_ent Ω).bij.mapsTo (D.ent_maps r s m)
theorem van (m : .of φ ∈ Z) : (Pt.of φ).comap pr ∈ Van F P ↔ ∀ r s, P r s → 𝔅.mat (φ.comp pr) r s = 0 := by
  simp only [D.zero m]
  exact ⟨fun h r s k b => norm_eq_zero.1 (h (b, r, s) k), fun h i k => norm_eq_zero.2 (h _ _ k i.1)⟩
variable {i k}
theorem str : .of φ ∈ above pr Z (Str F i k) ↔ .of φ ∈ Z ∧
    (∀ r s, s < r ∧ (s < k ∨ s = k ∧ i < r) → 𝔅.mat (φ.comp pr) r s = 0) ∧ 𝔅.mat (φ.comp pr) i k ≠ 0 :=
  and_congr_right fun m => (D.van m).and ((D.van m).trans (by simp)).not
theorem keep (hP : ∀ r s r' s', r ≤ r' → s' ≤ s → P r s → P r' s') (hg : g.1.BlockTriangular id) (hh : h.1.BlockTriangular id) (m : .of φ ∈ Z)
    (v : ∀ r s, P r s → 𝔅.mat (φ.comp pr) r s = 0) (r s) (q : P r s) : 𝔅.mat ((φ.comp (act g h)).comp pr) r s = 0 := by
  simp only [D.mat m, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun r' _ => ?_
  obtain a | a := lt_or_ge r' r
  · simp [hg a]
  obtain b | b := lt_or_ge s s'
  · simp [hh b]
  simp [v _ _ (hP _ _ _ _ a b q)]
theorem pivot (a : .of φ ∈ Z) (b : .of ψ ∈ Z) (e : 𝔅.mat (ψ.comp pr) i k = 𝔅.mat (φ.comp pr) i k) :
    ψ.comp (pr.comp (entry F i k)) = φ.comp (pr.comp (entry F i k)) := (𝔅.isSec_ent Ω).bij.injOn (D.ent_maps i k b) (D.ent_maps i k a) e

attribute [local irreducible] FarguesFontaineRing.mat entry Hol Hol.coord in
set_option maxHeartbeats 1000000 in
theorem isStrat (fix : ∀ (g h : GL (Fin N) K) i k, (∀ r s, g i r * h s k = (1 : GL (Fin N) K) i r * (1 : GL (Fin N) K) s k) →
    (act g h).comp (pr.comp (entry F i k)) = pr.comp (entry F i k)) : IsStrat 𝔅 act pr Z := by
  refine ⟨D.space, D.one, D.comp, fun P hP g h hg hh x m => ?_, fun i k lt => ?_⟩
  · obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
    exact ⟨D.stable g h m.1, (D.van (φ := φ.comp (act g h)) (D.stable g h m.1)).2 (D.keep hP hg hh m.1 ((D.van m.1).1 m.2))⟩
  obtain ⟨G, H, hG, hH⟩ := exists_unip i k K
  have uG (t) : Multivectors.Upper (G t) 1 := ⟨fun r s (l : s < r) => by simp +contextual [hG, rowOp_apply, up, l.ne']; omega, fun r => by simp +contextual [hG, rowOp_apply, up]⟩
  have uH (t) : Multivectors.Upper (H t) 1 := ⟨fun r s (l : s < r) => by simp +contextual [hH, colOp_apply, after, l.ne']; omega, fun r => by simp +contextual [hH, colOp_apply, after]⟩
  have trc (t) := fix (G t) (H t) i k fun r s => by simp [hG, hH, rowOp_apply, colOp_apply, up, after, Matrix.one_apply]
  have θc (u : Kˣ) := fix (BerkovichSpaces.diag (Pi.mulSingle i u)) (BerkovichSpaces.diag (Pi.mulSingle k u⁻¹)) i k fun r s => by
    simp +contextual [Matrix.diagonal_apply, Matrix.one_apply]
  have piv {Ω : Geo p} {φ ψ : R →ₐ[ℂ_[p]] Ω} (e : ψ.comp (pr.comp (entry F i k)) = φ.comp (pr.comp (entry F i k))) :
      𝔅.mat (ψ.comp pr) i k = 𝔅.mat (φ.comp pr) i k := by rw [← ent_eq, e, ent_eq]
  have mem {Ω : Geo p} {φ : R →ₐ[ℂ_[p]] Ω} (m : .of φ ∈ above pr Z (Str F i k)) {g h : GL (Fin N) K}
      (e : (act g h).comp (pr.comp (entry F i k)) = pr.comp (entry F i k)) (hg : g.1.BlockTriangular id) (hh : h.1.BlockTriangular id) :
      .of (φ.comp (act g h)) ∈ above pr Z (Str F i k) :=
    D.str.2 ⟨D.stable g h (x := .of φ) m.1, D.keep (by omega) hg hh m.1 (D.str.1 m).2.1, (piv (by rw [AlgHom.comp_assoc, e])).trans_ne (D.str.1 m).2.2⟩
  refine ⟨{
    c := pr.comp (entry F i k)
    v := fun j => pr.comp (entry F (j.elim (·.1) fun _ => i) (j.elim (fun _ => k) (·.1)))
    sgn := Sum.isRight
    tr := ⟨fun t => act (G t) (H t), Eq.trans (by simp) D.one, fun a b => by refine Eq.trans ?_ (D.comp ..).symm; rw [ H.map_add_eq_mul, add_comm, G.map_add_eq_mul]⟩
    θ := ⟨⟨fun u => act (BerkovichSpaces.diag (Pi.mulSingle i u)) (BerkovichSpaces.diag (Pi.mulSingle k u⁻¹)), Eq.trans (by simp) D.one⟩, fun a b => by
      dsimp only; refine Eq.trans ?_ (D.comp ..).symm; rw [ ← map_mul, ← map_mul, ← Pi.mulSingle_mul, ← Pi.mulSingle_mul, mul_inv, mul_comm a]⟩
    E := fun Ω φ ψ => ψ.comp (pr.comp (entry F i k)) = φ.comp (pr.comp (entry F i k)) ∧ ψ.comp par = φ.comp par ∧
      ∀ r s, minor i k (𝔅.mat (ψ.comp pr)) r s = minor i k (𝔅.mat (φ.comp pr)) r s
    equiv := fun _ => ⟨fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩, fun a => ⟨a.1.symm, a.2.1.symm, fun r s => (a.2.2 r s).symm⟩,
      fun a b => ⟨b.1.trans a.1, b.2.1.trans a.2.1, fun r s => (b.2.2 r s).trans (a.2.2 r s)⟩⟩
    same := And.left, tr_c := trc, θ_c := θc
    θ_tr := fun u t => ⟨Sum.elim (fun r => t (.inl r) * u) fun s => ↑u⁻¹ * t (.inr s),
      (D.comp ..).trans (Eq.trans (congrArg₂ act ?g ?h) (D.comp ..).symm)⟩ }, {
    space := (D.space.closedIn ⟨_, (isClosed_van _).preimage (Pt.continuous_comap pr), rfl⟩).openIn
      ⟨_, (isClosed_van _).isOpen_compl.preimage (Pt.continuous_comap pr), by rw [above, Str, Set.diff_eq, Set.preimage_inter, Set.inter_assoc]⟩
    c_maps := fun _ m => D.ent_maps _ _ m.1
    v_maps := fun _ _ m => D.ent_maps _ _ m.1
    c_ne := fun _ m => (ent_eq i k).trans_ne (D.str.1 m).2.2
    closed := ?closed, cont := fun V hV c s ε hε => ?cont
    tr := fun φ m t => ⟨mem m (trc t) (uG t).1 (uH t).1, ⟨congrArg φ.comp (trc t), congrArg φ.comp (D.fix _ _), fun r s => ?t1⟩, ?t2⟩
    θ := fun φ m u => ⟨mem m (θc u) (Matrix.blockTriangular_diagonal _) (Matrix.blockTriangular_diagonal _),
      ⟨congrArg φ.comp (θc u), congrArg φ.comp (D.fix _ _), fun r s => ?u1⟩, ?u2⟩
    inj := fun φ ψ a b e v => ?inj, lift := fun {Ω} φ m v hv dv => ?lift, bdd := fun V hV c M => ?bdd },
    rfl, fun _ => rfl, fun t => ⟨_, _, uG t, uH t, rfl⟩⟩
  case g =>
    refine Units.ext (Matrix.ext fun r s => ?_)
    by_cases a : r = i <;> by_cases b : s = i <;> simp [hG, rowOp_apply, up, a, b, eq_comm (a := i)]
  case h =>
    refine Units.ext (Matrix.ext fun r s => ?_)
    by_cases a : r = k <;> by_cases b : s = k <;> simp [hH, colOp_apply, after, a, b, eq_comm (a := k)]
  case closed =>
    simp only [AlgHom.comp_assoc]
    refine cond_and (cond_eq _ _) (cond_and (cond_eq _ _) (cond_all fun r => cond_all fun s => ?_))
    have := cond_poly 𝔅 (Z := times (above pr Z (Str F i k)) (above pr Z (Str F i k)))
      (fun j : Bool × Fin N × Fin N => ((bif j.1 then includeRight else includeLeft).comp pr).comp (entry F j.2.1 j.2.2))
      (by rintro ⟨_ | _, r, s⟩ x m; exacts [D.ent_maps r s m.1.1, D.ent_maps r s m.2.1])
      (minor i k (.of fun r s => .X (true, r, s)) r s) (minor i k (.of fun r s => .X (false, r, s)) r s)
    simpa only [minor, map_sub, map_mul, Matrix.of_apply, MvPolynomial.aeval_X, cond, ent_eq] using this
  case cont =>
    have key (G : AddChar (CellParameterIndex i k → K) (GL (Fin N) K)) (c : ∀ r s, Continuous fun t => (G t).1 r s) : Tendsto G (𝓝 0) (𝓝 1) :=
      (Units.continuous_iff.2 ⟨continuous_matrix c, ((continuous_matrix c).comp continuous_neg).congr fun t =>
        congrArg Units.val (G.map_neg_eq_inv t)⟩).tendsto' 0 1 G.map_zero_eq_one
    have a := (key G fun r s => by simp only [hG, rowOp_apply, up]; split_ifs <;> fun_prop).inv
    have b := key H fun r s => by simp only [hH, colOp_apply, after]; split_ifs <;> fun_prop
    rw [inv_one] at a
    simpa using (a.prodMk_nhds b).eventually (D.cont V (fun _ m => (hV m).1) c s ε hε)
  case t1 =>
    simp only [AddChar.coe_mk, minor, D.mat m.1, hG, hH, map_rowOp, map_colOp, mul_colOp, rowOp_mul, up, after, lt_irrefl, dite_false, map_zero]; ring
  case t2 =>
    rintro (j | j) <;> simp [ent_eq, D.mat m.1, hG, hH, map_rowOp, map_colOp, mul_colOp, rowOp_mul, up, after, j.2, Algebra.smul_def, Algebra.commutes]
  case u1 =>
    by_cases a : r = i
    · simp only [minor, a, sub_self]
    by_cases b : s = k
    · simp only [minor, b]; ring
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, minor, D.mat m.1, coe_diag, Matrix.diagonal_map (RingHom.map_zero _), Matrix.mul_diagonal,
      Matrix.diagonal_mul, ← Algebra.commutes, ← Algebra.smul_def]
    simp [a, b]
  case u2 => rintro (j | j) <;> simp [ent_eq, D.mat m.1, j.2.ne, j.2.ne', Algebra.smul_def, Algebra.commutes]
  case inj =>
    simp only [ent_eq] at v e
    refine D.inj a.1 b.1 (Matrix.ext fun r s => mul_left_cancel₀ (D.str.1 a).2.2 ?_) e.2.1.symm
    obtain ⟨c, d⟩ := cross lt (D.str.1 a).2.1 (D.str.1 b).2.1 (piv e.1)
    have := e.2.2 r s
    rw [minor, minor, piv e.1, (le_or_gt i r).elim (c r) fun l => (v (.inl ⟨r, l⟩)).symm,
      (le_or_gt s k).elim (d s) fun l => (v (.inr ⟨s, l⟩)).symm] at this
    exact (sub_left_inj.1 this).symm
  case lift =>
    simp only [ent_eq] at dv ⊢
    obtain ⟨m, z, ne⟩ := D.str.1 m
    obtain ⟨y, w, z', e, mi, hy⟩ := exists_mat lt z ne (𝔅.W Ω ^ F.a) (D.mem m)
      v hv fun r s => dv (.inl r) (.inr s) rfl rfl
    have dt := det_eq_of_chio_minors ne e mi
    obtain ⟨ψ, m', q, hψ⟩ := D.lift m y w dt
    rw [← hψ] at z' e mi hy
    exact ⟨ψ, D.str.2 ⟨m', z', e.trans_ne ne⟩, ⟨D.pivot m m' e, q, mi⟩, hy⟩
  case bdd =>
    simp only [ent_eq]
    have sub : V ⊆ Z := fun _ m => (hV m).1
    choose n cn hn using fun r s => 𝔅.cont R Empty Unit Empty.elim (fun _ => pr.comp (entry F r s)) (.X (.inr ())) V (·.elim)
      fun _ => (D.ent_maps r s).mono_left sub
    simp only [MvPolynomial.aeval_X, Sum.elim_inr, ent_eq] at hn
    obtain ⟨B, hB⟩ := (isCompact_iUnion fun r => isCompact_iUnion fun s => c.image_of_continuousOn
      (f := fun x => (n i k x * n r s x + n r k x * n i s x + max (n r k x) (M * n i k x) * max (n i s x) (M * n i k x)) / n i k x)
      (ContinuousOn.div₀ (by fun_prop) (cn i k) fun x m => by
        obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
        simpa [hn _ _ Ω φ m] using (D.str.1 (hV m)).2.2)).bddAbove
    obtain ⟨V', a, b, h⟩ := D.bdd V sub c B
    refine ⟨V' ∩ (Pt.comap pr ⁻¹' Van F (fun r s => s < r ∧ (s < k ∨ s = k ∧ i < r)) ∩
      Pt.comap (pr.comp (entry F i k)) ⁻¹' (Pt.comap (pr.comp (entry F i k)) '' V)), ?_,
      b.inter_right (((isClosed_van _).preimage (Pt.continuous_comap _)).inter
        ((c.image (Pt.continuous_comap _)).isClosed.preimage (Pt.continuous_comap _))), fun {Ω} φ ψ m m' e v => ?_⟩
    · rintro x ⟨m, v, y, hy, e⟩
      refine ⟨a m, v, fun q => (hV hy).2.2 ?_⟩
      rintro ⟨b, r, s⟩ ⟨rfl, rfl⟩
      exact Eq.trans (by simpa using DFunLike.congr_fun e (Hol.coord _ b 1)) (q (b, r, s) ⟨rfl, rfl⟩)
    obtain ⟨-, z, ne⟩ := D.str.1 (hV m)
    rw [piv e.1] at v
    obtain ⟨c, d⟩ := cross lt z (D.str.1 m').2.1 (piv e.1)
    refine ⟨h m m'.1 e.2.1 (det_eq_of_chio_minors ne (piv e.1) e.2.2) fun r s => le_trans ?_ (hB (Set.mem_iUnion₂.2 ⟨r, s, _, m, rfl⟩)), m'.2.1,
      _, m, congrArg Pt.of e.1.symm⟩
    have := eq_add_of_sub_eq (e.2.2 r s)
    rw [piv e.1] at this
    simp only [hn _ _ Ω φ m]
    rw [le_div_iff₀' (norm_pos_iff.2 ne), ← norm_mul, this]
    exact norm_add_le_of_le (norm_sub_le_of_le (norm_mul_le _ _) (norm_mul_le _ _)) (norm_mul_le_of_le
      (le_max_iff.2 ((le_or_gt i r).imp (fun l => by rw [c r l]) fun l => v (.inl ⟨r, l⟩)))
      (le_max_iff.2 ((le_or_gt s k).imp (fun l => by rw [d s l]) fun l => v (.inr ⟨s, l⟩))))
end Data
end ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition.Cells
