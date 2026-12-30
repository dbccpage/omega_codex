import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.SubstitutionSolutions
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.Jets
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.LineJets
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} {S : D.K.Lev}
  {J B B' Λ : Type} [Fintype J] [CommRing B] [CommRing B'] [CommRing Λ] [Algebra Λ B] {d : Exp J n} {π : Equiv.Perm (Fin (n + 1))} {E : Scal O} {R R' : ArtinLocalAlgebra E.κ}

section
variable (d) (t : Fin n → B) (l : J → B) (N : Mat n B)
def conj : Mat n B →ₗ[B] Mat n B :=
  ⟨⟨fun y => scaledMul d t l (1 - N) (scaledMul d t l y (1 + N)), fun _ _ => by rw [dmul_add_left, dmul_add_right]⟩, fun _ _ => by simp [dmul_smul_left, dmul_smul_right]⟩
variable {d t l N} {y : Mat n B} {a b : B}
theorem conj_map (f : B →+* B') : (conj d t l N y).map f = conj d (f ∘ t) (f ∘ l) (N.map f) (y.map f) := by
  simp [conj, map_scaledMul, Matrix.map_add, Matrix.map_sub]
theorem smul_map (f : B →+* B') : (a • N).map f = f a • N.map f := by ext; simp
theorem sq_map (f : B →+* B') (sq : scaledMul d t l N N = 0) : scaledMul d (f ∘ t) (f ∘ l) (N.map f) (N.map f) = 0 := by simp [← map_scaledMul, sq]
theorem sq_smul (sq : scaledMul d t l N N = 0) : scaledMul d t l (a • N) (a • N) = 0 := by simp [dmul_smul_left, dmul_smul_right, sq]

variable (ok : d.Ok)
include ok
theorem conj_zero : conj d t l 0 y = y := by simp [conj, ok.one_mul, ok.mul_one]
theorem conj_eq : conj d t l (a • N) y = y + a • (scaledMul d t l y N - scaledMul d t l N y) - (a * a) • scaledMul d t l N (scaledMul d t l y N) := by
  simp only [conj, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_add_neg (1 : Mat n B), ← neg_smul, dmul_add_left, dmul_add_right, dmul_smul_left, dmul_smul_right, ok.one_mul, ok.mul_one]
  module

variable (sq : scaledMul d t l N N = 0)
include sq
theorem conj_comm (h : scaledMul d t l N y = scaledMul d t l y N) : conj d t l (a • N) y = y := by simp [conj_eq ok, ← h, ← ok.assoc, sq]
theorem one_add : scaledMul d t l (1 + a • N) (1 + b • N) = 1 + (a + b) • N := by
  simp only [dmul_add_left, dmul_add_right, dmul_smul_left, dmul_smul_right, ok.one_mul, ok.mul_one, sq]; module
theorem conj_conj : conj d t l (b • N) (conj d t l (a • N) y) = conj d t l ((a + b) • N) y := by
  simp only [conj, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_add_neg, ← neg_smul, neg_add_rev, ← one_add ok sq, ok.assoc]
theorem cancel : scaledMul d t l (1 + N) (scaledMul d t l (1 - N) y) = y := by
  simpa [ok.assoc, ok.one_mul, sub_eq_add_neg] using congrArg (scaledMul d t l · y) (one_add ok sq (a := 1) (b := -1))
end

theorem lin_eq (F : Mat n B →ₗ[B] Mat n B) (y i k) : F y i k = ∑ a, ∑ b, y a b * F (.single a b 1) i k := by
  have : y = ∑ a, ∑ b, y a b • Matrix.single a b 1 := by simpa using y.matrix_eq_sum_single
  simpa only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using congrArg (F · i k) this

theorem reframe_map (f : B →+* B') (N) (P : Pl D J n B) : (reframe d N P).map f = reframe d (fun v => (N v).map f) (P.map f) :=
  Pl.ext rfl rfl rfl (funext₂ fun _ _ => El.ext (conj_map f) (funext fun _ => f.map_zero)) rfl rfl
    (funext fun v => El.ext (by simp [reframe, Pl.mul, map_scaledMul, Matrix.map_add]; rfl) (funext fun _ => f.map_zero)) rfl rfl

theorem isFlaggedInOrder_map {L : Loc D.K n B} (h : Flagged π L) (f : B →+* B') : Flagged π (L.map f) :=
  ⟨(congrArg f h.w).trans f.map_zero, fun v g i k o => (congrArg f (h.tri v g i k o)).trans f.map_zero, fun v g i => congrArg f (h.chr v g i)⟩

open Polynomial in
theorem value {𝔭 P s t a b} (h : IsFn (O := O) S d π 𝔭 P s t a b) (F : PlainUniversalRing O D J n →+* B) (l : fl O S d ∅ π ≤ RingHom.ker F) (un : ∀ b ∉ 𝔭, IsUnit (F b)) :
    ∃ u, F a = F b * u ∧ F (hk O D d π s) = u * F (hk O D d π t) ∧ P.eval₂ (F.comp (hk O D d π).toRingHom) u = 0 := by
  have l : sat (fl O S d ∅ π) 𝔭 ≤ RingHom.ker F := Ideal.span_le.2 fun r ⟨u, n, m⟩ => (un u n).mul_right_eq_zero.1 ((map_mul ..).symm.trans (l m))
  obtain ⟨u, e⟩ := (un b h.ne).dvd (a := F a)
  have q := RingHom.mem_ker.1 (l h.eq)
  have r := RingHom.mem_ker.1 (l h.root)
  rw [map_sub, map_mul, map_mul, e] at q
  rw [← eval₂_at_apply, e, scaleRoots_eval₂_mul, eval₂_map] at r
  exact ⟨u, e, (un b h.ne).mul_left_cancel (by linear_combination -q), ((un b h.ne).pow _).mul_right_eq_zero.1 r⟩

variable (S d) in
structure Near (z : PlainUniversalRing O D J n →ₐ[O] E.Λ) (x : Tay E (PlainUniversalRing O D J n) R) : Prop where
  pt : x.pt = z
  loc : IsLocalHom z
  mem : plainSolutionIdeal O d D.K.G S ≤ x.ker

variable {z : PlainUniversalRing O D J n →ₐ[O] E.Λ} {x y : Tay E (PlainUniversalRing O D J n) R}
theorem Near.map (h : Near S d z x) (f : R →ₐ[E.κ] R') : Near S d z (x.map f) := ⟨h.pt, h.loc, h.mem.trans (RealPair.ker_map x f)⟩
theorem Near.unit (h : Near S d z x) {b} : IsUnit (x.f b) ↔ b ∉ RingHom.ker z := by simp [Lat.unit_iff_r, x.res, h.pt]
theorem Near.fl_le_jet_ker (h : Near S d z x) (f : Flagged π x.sol.toLoc) : fl O S d ∅ π ≤ x.ker := (fl_le_ker_iff x.f).2 ⟨h.mem, fun _ => False.elim, f⟩

variable (ok : d.Ok)
include ok

theorem reframe_zero {P : Pl D J n B} (h : IsPlainSolution d D.K.G Λ S P) : reframe d (fun _ => 0) P = P :=
  Pl.ext rfl rfl rfl (funext₂ fun v g => El.ext (conj_zero ok) (h.c_e v g).symm) rfl rfl (funext fun v => El.ext (by simp [reframe, Pl.mul, ok.mul_one]) (h.j_e v).symm) rfl rfl

theorem isPl_reframe_of_sq_eq_zero {P : Pl D J n B} (h : IsPlainSolution d D.K.G Λ S P) {N : WildPrime D.K → Mat n B} (sq : ∀ v, P.mul d (N v) (N v) = 0) : IsPlainSolution d D.K.G Λ S (reframe d N P) := by
  refine ⟨⟨h.δ_mul, h.δ_cont, h.δ_tors, fun _ _ => rfl, fun v => ?_, fun v g k => ?_, fun v i k => ?_, fun v m g k e => ⟨?_, (h.link v m g k e).2⟩⟩,
    h.junk, h.mul, h.cont, h.x, h.unr, h.chart, h.η_zero, fun _ => rfl, fun v g => ?_, fun v m => ?_⟩
  · simpa [reframe, conj, h.c_one] using conj_comm (a := 1) ok (sq v) (ok.mul_one.trans ok.one_mul.symm)
  · simp only [reframe, Pl.mul, h.c_mul, ok.assoc, cancel ok (sq v)]
  · exact (IsCont.sum _ fun a _ => .sum _ fun b _ => (h.c_cont v a b).mul (.const _)).congr fun g => (lin_eq (conj d P.t P.l (N v)) (P.c v g).y i k).symm
  · simp only [reframe, (h.link v m g k e).1, star_of_mem (D.K.le m), congrArg N (base_eq_of_carry m)]
  · simpa only [reframe, Pl.mul, ok.assoc, cancel ok (sq v)] using congrArg (P.mul d · (1 + N v)) (h.frame v g)
  · simpa only [reframe, Pl.mul, ok.assoc, star_of_mem (D.K.le m), base_eq_of_carry m] using congrArg (P.mul d · (1 + N v)) (h.j_link v m)

namespace Near
variable (h : Near S d z x)
include h
theorem isPlainSolution_jet : IsPlainSolution d D.K.G E.Λ S x.sol := by obtain ⟨rfl, _, m⟩ := h; exact (Std.jet_iff ⟨ok, .inl rfl⟩ x).1 m

theorem exists_sol {P : Pl D J n R} (s : IsPlainSolution d D.K.G E.Λ S P) (r : P.map R.r.toRingHom = x.sol.map R.r.toRingHom) : ∃ y, Near S d z y ∧ y.sol = P := by
  have st : Std D d D.K.G := ⟨ok, .inl rfl⟩
  have := h.loc
  obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := st.exists_jet z s (r.trans (h.pt ▸ congrArg (Pl.map · (uP O D J n)) (funext x.res)))
  exact ⟨y, ⟨rfl, this, (st.jet_iff y).2 s⟩, rfl⟩

theorem hk_eq (e : dat d π y.sol = dat d (1 : Equiv.Perm (Fin (n + 1))) x.sol) (s) : y.f (hk O D d π s) = x.f (hk O D d (1 : Equiv.Perm (Fin (n + 1))) s) := by
  rw [← uT_map_comp_hk ok π.injective, ← uT_map_comp_hk ok (Equiv.injective _)] at e
  exact congrArg (·.f s) (RealPair.jet_ext (x := x.comp (hk O D d (1 : Equiv.Perm (Fin (n + 1))))) (y := y.comp (hk O D d π)) (RealPair.loc_comp (h.pt ▸ h.loc) _) fun a => by
    simpa only [Rep.dat_co_map, uT, Rep.dat_co_of, Tay.comp_f] using congrArg (·.co a) e.symm).symm

theorem exists_reframe {N : WildPrime D.K → Mat n R} (sq : ∀ v, x.sol.mul d (N v) (N v) = 0) {a} (r : R.r a = 0) :
    ∃ y, Near S d z y ∧ y.sol = reframe d (fun v => a • N v) x.sol :=
  h.exists_sol ok (isPl_reframe_of_sq_eq_zero ok (h.isPlainSolution_jet ok) fun v => sq_smul (sq v)) <| by
    refine .trans ?_ (congrArg _ (reframe_zero ok (h.isPlainSolution_jet ok)))
    rw [reframe_map, reframe_map]; congr 1; ext; simp [r]

theorem exists_perm (r : ∀ v g i, R.r (x.sol.δ v g (π i)) = R.r (x.sol.δ v g i)) (w : x.sol.w = 0)
    (tri : ∀ (v : WildPrime D.K) (g i k), Out (up v.1) i k → (x.sol.c v g).y (π i) (π k) = 0) (chr : ∀ v g i, (x.sol.c v g).y (π i) (π i) = x.sol.δ v g i) :
    ∃ y : Tay E _ R, Near S d z y ∧ fl O S d ∅ π ≤ y.ker ∧ ∀ s, y.f (hk O D d π s) = x.f (hk O D d (1 : Equiv.Perm (Fin (n + 1))) s) := by
  have s := h.isPlainSolution_jet ok
  obtain ⟨P, eP⟩ : ∃ P, x.sol = P := ⟨_, rfl⟩
  rw [eP] at s r w tri chr
  obtain ⟨y, k, e⟩ := h.exists_sol ok (P := { P with δ := fun v g => P.δ v g ∘ π.symm })
    ⟨⟨fun _ _ _ _ => s.δ_mul .., fun _ _ => s.δ_cont .., fun v g _ => s.δ_tors v g _, s.c_e, s.c_one, s.c_mul, s.c_cont,
      fun v m g k e => (s.link v m g k e).imp_right (congrArg (· ∘ π.symm))⟩, s.junk, s.mul, s.cont, s.x, s.unr, s.chart, s.η_zero, s.j_e, s.frame, s.j_link⟩
    (by rw [eP]; exact Pl.ext rfl (funext₃ fun v g i => (r v g (π.symm i)).symm.trans (by rw [π.apply_symm_apply]; rfl)) rfl rfl rfl rfl rfl rfl rfl)
  refine ⟨y, k, k.fl_le_jet_ker (by rw [e]; exact ⟨w, tri, fun v g i => by simpa using chr v g (π.symm i)⟩), h.hk_eq ok ?_⟩
  have c (τ) (y : Mat n R) : (figureMatrix d ∅ π τ y - 1).charpoly = (figureMatrix d ∅ id τ y - 1).charpoly :=
    .trans (congrArg _ (by ext; simp [figureMatrix, Matrix.one_apply])) (Matrix.charpoly_reindex π.symm _)
  rw [e, eP]
  simp [dat, c, parameters₂, comp_def]

theorem lift (sm : SmoothAt (plainLocalToUniversal O D J n) (plainLocalIdeal O D d D.K.G) (plainSolutionIdeal O d D.K.G S) (RingHom.ker z)) {f : R' →ₐ[E.κ] R} (onto : Surjective f) {L l}
    (k : IsPlainLocalData d D.K.G E.Λ L l) (e : L.map f = x.sol.toLoc) (el : f ∘ l = x.sol.l) : ∃ y, (Near S d z y ∧ y.sol.toLoc = L ∧ y.sol.l = l) ∧ y.map f = x := by
  obtain ⟨rfl, loc, h⟩ := h
  have co {R} (x : Tay E (PlainUniversalRing O D J n) R) (a) : x.f (plainLocalToUniversal O D J n (Ser.X O a)) = Sum.elim x.sol.toLoc.co x.sol.l a := by
    rw [plainLocalToUniversal, Ser.ev_X (by exact fun | .inl a => Pl.uP_mem' (.inl (.loc a)) | .inr a => Ser.X_mem _)]
    obtain a | a := a
    exacts [(Pl.co_map x.f (uP O D J n) (.inl (.loc a))).symm, rfl]
  have eq (a) : f (Sum.elim L.co l a) = x.f (plainLocalToUniversal O D J n (Ser.X O a)) := by
    rw [co, ← e, ← el]; cases a
    exacts [(Rep.loc_co_map ..).symm, rfl]
  have i := RealPair.loc_comp loc (plainLocalToUniversal O D J n)
  obtain ⟨u, ⟨pt, hu⟩, -⟩ := Tay.existsUnique (x.pt.comp (plainLocalToUniversal O D J n)) (fun a => by rw [← Lat.r_map f, eq]; exact x.res _) k.fg
  rw [← pt] at i
  obtain ⟨y, le, m, rfl⟩ := x.lift sm h onto ((Std.jet_loc_iff ⟨ok, .inl rfl⟩ u).2 (by simpa only [uQ, Rep.loc_map_of, hu, Sum.elim_inl, Sum.elim_inr, Rep.loc_of_co] using k))
    (RealPair.jet_ext i fun a => (congrArg f (hu a)).trans (eq a))
  replace hu (a) := (co y a).symm.trans (hu a)
  exact ⟨y, ⟨⟨congrArg Tay.pt m, loc, le⟩, by rw [← Rep.loc_of_co y.sol.toLoc, ← Rep.loc_of_co L]; exact congrArg _ (funext fun a => hu (.inl a)), funext fun a => hu (.inr a)⟩, m⟩

end Near
end ArtinAllFields.EF.LocalAtP.TripodSolutions.LineJets
