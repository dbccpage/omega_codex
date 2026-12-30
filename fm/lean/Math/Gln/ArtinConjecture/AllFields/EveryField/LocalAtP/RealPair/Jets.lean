import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RatioDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Flag
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.RealPair
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {D : Setting p} {n : ℕ} {S : D.K.Lev} {H : Subgroup (𝔾 p)}
  {E : Scal O} {R R' : ArtinLocalAlgebra E.κ} {σ τ J B B' Λ : Type} [CommRing B] [CommRing B'] [CommRing Λ] [Algebra Λ B]

def lowerShiftMatrix (ζ : B) (t : Fin n → B) : Mat n B := .of fun i k => if i.1 = n / 2 + 1 + k.1 then ζ * ∏ j : Fin n with ¬ (k.1 ≤ j.1 ∧ j.1 < i.1), t j else 0
theorem turnMat_eq (ζ : B) (t : Fin n → B) (v) : turnMat D ζ t v = if v ∈ DistinguishedWildPrimes D then if up v.1 then 1 + lowerShiftMatrix ζ t else (1 + lowerShiftMatrix ζ t)ᵀ else 1 := by
  show 1 + (if v ∈ DistinguishedWildPrimes D then if up v.1 then lowerShiftMatrix ζ t else (lowerShiftMatrix ζ t)ᵀ else 0) = _
  split_ifs <;> simp
theorem lowerShiftMatrix_zero (t : Fin n → B) : lowerShiftMatrix 0 t = 0 := by ext; simp [lowerShiftMatrix]
theorem omul_one_add_lowerShiftMatrix {a b : B} (h : a + b = 0) (t : Fin n → B) : triangularAlgebraMul t (1 + lowerShiftMatrix a t) (1 + lowerShiftMatrix b t) = 1 := by
  have z : triangularAlgebraMul t (lowerShiftMatrix a t) (lowerShiftMatrix b t) = 0 := by
    ext i k; refine (orderMul_apply ..).trans (Finset.sum_eq_zero fun m _ => ?_)
    simp only [lowerShiftMatrix, Matrix.of_apply]; split_ifs <;> first | omega | simp
  have : lowerShiftMatrix a t + lowerShiftMatrix b t = 0 := by ext; simp [lowerShiftMatrix, ite_add_ite, ← add_mul, h]
  simp [add_orderMul, orderMul_add, z, add_assoc, this]
theorem turnMat_inv {a b : B} (h : a + b = 0) (t : Fin n → B) (v) : triangularAlgebraMul t (turnMat D a t v) (turnMat D b t v) = 1 := by
  simp only [turnMat_eq]; split_ifs
  exacts [omul_one_add_lowerShiftMatrix h t, by rw [← orderMul_transpose, omul_one_add_lowerShiftMatrix (by rwa [add_comm]), Matrix.transpose_one], one_orderMul _ _]
theorem turnMat_map (f : B →+* B') (ζ) (t : Fin n → B) (v) : (turnMat D ζ t v).map f = turnMat D (f ζ) (f ∘ t) v := by
  simp only [turnMat_eq]; split_ifs <;> ext <;> simp [lowerShiftMatrix, Matrix.one_apply, apply_ite f, -Matrix.transpose_add]
@[simp] theorem turnMat_zero (t : Fin n → B) (v) : turnMat D 0 t v = 1 := by simp [turnMat_eq, lowerShiftMatrix_zero]

theorem turn_map (f : B →+* B') (ζ) (P : Pl D J n B) : (P.turn ζ).map f = (P.map f).turn (f ζ) := by
  refine Pl.ext rfl rfl rfl (funext₂ fun v g => El.ext ?_ (funext fun _ => f.map_zero)) rfl rfl (funext fun v => El.ext ?_ (funext fun _ => f.map_zero))
    (Subsingleton.elim _ _) rfl <;> simp [Pl.turn, map_orderMul, turnMat_map, apply_ite f, Loc.map]

theorem turn_zero {P : Pl D Empty n B} (e : (P.turn 0).toLoc = P.toLoc) (j : ∀ v, (P.j v).e = 0) : P.turn 0 = P :=
  Pl.ext rfl (congrArg (·.δ) e) rfl (congrArg (·.c) e) rfl rfl (funext fun v => El.ext (by simp [Pl.turn]) (j v).symm) (Subsingleton.elim _ _) rfl

theorem toK_turn (P : Pl D Empty n B) (ζ) : (P.turn ζ).toK = P.toK.turn ζ := rfl

theorem isPl_turn_of_isPlainLocalData {P : Pl D Empty n B} {ζ} (h : IsPlainSolution 0 H Λ S P) (u : P.Units 0) (l : IsPlainLocalData 0 H Λ (P.turn ζ).toLoc Empty.elim) : IsPlainSolution 0 H Λ S (P.turn ζ) := by
  obtain ⟨P, e, r⟩ := P
  obtain rfl : e = Empty.elim := Subsingleton.elim _ _
  refine ⟨l, h.junk, h.mul, h.cont, h.x, h.unr, h.chart, h.η_zero, fun _ => rfl, fun v g => ?_, fun v m => ?_⟩
  · have := h.frame v g
    simp only [Pl.mul, Pl.turn, dmul_zero_exp_eq_omul] at this ⊢
    rw [orderMul_assoc, ← orderMul_assoc _ (turnMat D _ _ v), turnMat_inv (by split <;> simp), one_orderMul, ← orderMul_assoc, this, orderMul_assoc]
  have := h.j_link v m
  have s := isAssociativeExponents_zero.star_mul (D := D) (g := carry D v) (u.j (base D v)) ⟨_, (congrFun₂ dmul_zero_exp_eq_omul _ _).trans (turnMat_inv (add_neg_cancel ζ) P.t (base D v))⟩
  simp only [Pl.mul, Pl.turn, dmul_zero_exp_eq_omul, Lo.up_base, if_true] at this s ⊢
  rw [s, ← orderMul_assoc, ← this]; congr 1
  split_ifs with k
  · rw [star_of_mem ((Lo.carry_E v).2 k)]; simp [turnMat_eq, Lo.base_mem_VV_iff, Lo.up_base, k]
  refine (isAssociativeExponents_zero.star_eq (mt (Lo.carry_E v).1 k) ?_).symm
  rw [dmul_zero_exp_eq_omul, ← turnMat_inv (add_neg_cancel ζ) P.t v]; congr 1
  simp [turnMat_eq, Lo.base_mem_VV_iff, Lo.up_base, k, apply_ite Matrix.transpose]

section
variable [IsCNL O] {x y : Tay E (Ser O σ) R}
theorem loc_comp {z : Ser O σ →ₐ[O] E.Λ} (_ : IsLocalHom z) (g : Ser O τ →ₐ[O] Ser O σ) : IsLocalHom (z.comp g) := ⟨fun a u => .of_map g a (.of_map z _ u)⟩

theorem pt_ext (_ : IsLocalHom x.pt) (h : ∀ i, R.r (x.f (Ser.X O i)) = R.r (y.f (Ser.X O i))) : x.pt = y.pt :=
  Ser.hom_ext _ _ fun i => FaithfulSMul.algebraMap_injective E.Λ E.κ (by rw [← x.res, h, y.res])

theorem jet_ext (l : IsLocalHom x.pt) (h : ∀ i, x.f (Ser.X O i) = y.f (Ser.X O i)) : x = y :=
  let ⟨_, fg, m⟩ := x.fin
  (Tay.existsUnique x.pt (fun _ => x.res _) (fg.of_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun _ => m _)))).unique ⟨rfl, fun _ => rfl⟩
    ⟨(pt_ext l fun i => by rw [h]).symm, fun i => (h i).symm⟩

def IsJetCoordinate (M : Submodule E.Λ R) (a : R) : Prop := a ∈ M ∧ ∃ c ∈ maximalIdeal E.Λ, R.r a = algebraMap _ _ c

theorem exists_jet {a : σ → R} {M} (fg : M.FG) (h : ∀ i, IsJetCoordinate M (a i)) : ∃ x : Tay E (Ser O σ) R, IsLocalHom x.pt ∧ ∀ i, x.f (Ser.X O i) = a i := by
  choose m c hc r using h
  have l := (Ser.isLocalHom_iff (Ser.ev O c)).2 (by simpa only [Ser.ev_X hc])
  obtain ⟨x, ⟨e, h⟩, -⟩ := Tay.existsUnique (Ser.ev O c) (a := a) (by simpa only [Ser.ev_X hc]) (fg.of_le (Submodule.span_le.2 (Set.range_subset_iff.2 m)))
  exact ⟨x, e ▸ l, h⟩
end

theorem ker_map [Algebra O B] (x : Tay E B R) (f : R →ₐ[E.κ] R') : x.ker ≤ (x.map f).ker := fun _ h => (congrArg f h).trans (map_zero f)
theorem sol_map (x : Tay E (PlainUniversalRing O D J n) R) (f : R →ₐ[E.κ] R') : (x.map f).sol = x.sol.map f := rfl
theorem sol_co (x : Tay E (PlainUniversalRing O D J n) R) (a) : x.sol.co a = x.f (Ser.X O a) := by rw [Pl.co_map, uP, Pl.co_of]

variable [IsScal p O]
theorem sol_ext {x y : Tay E (PlainUniversalRing O D J n) R} (l : IsLocalHom x.pt) (h : x.sol = y.sol) : x = y := jet_ext l fun _ => by rw [← sol_co, h, sol_co]

theorem sol_comp (x : Tay E (Ser O σ) R) {P : Pl D J n (Ser O σ)} (m : ∀ a, P.co a ∈ maximalIdeal _) : (x.comp (P.hom O)).sol = P.map x.f.toRingHom :=
  (congrArg (Pl.map x.f) (Pl.map_hom (O := O) m) :)
theorem sol_comp_toK (x : Tay E (PlainUniversalRing O D J n) R) : (x.comp (toK O D J n)).sol = x.sol.toK :=
  (sol_comp x (Pl.plain_mem (fun a => Pl.uP_mem' (.inl a)) fun _ => Ser.X_mem _)).trans (Pl.plain_map _ _ _)
theorem sol_turnHom (x : Tay E (PlainUniversalRing O D Unit n) R) : (x.comp (((uP O D Unit n).turn ((uP O D Unit n).l ())).hom O)).sol = x.sol.turn (x.sol.l ()) := by
  refine (sol_comp x fun a => ?_).trans (turn_map _ _ _)
  have z (i) : residue (PlainUniversalRing O D Unit n) (Ser.X O i) = 0 := (residue_eq_zero_iff _).2 (Ser.X_mem i)
  have {B : Type} [CommRing B] : (Pl.of fun _ => 0 : Pl D Unit n B).turn 0 = .of fun _ => 0 :=
    turn_zero (P := .of fun _ => 0) (Loc.ext rfl rfl rfl (funext₂ fun _ _ => El.ext (by simp [Pl.turn]) rfl)) fun _ => rfl
  rw [← residue_eq_zero_iff, ← Pl.co_map, turn_map, show residue _ ((uP O D Unit n).l ()) = 0 from z _, uP, Pl.map_of]
  simp only [z, this, Pl.co_of]

theorem exists_sol {P : Pl D J n R} {M} (fg : M.FG) (h : ∀ a, IsJetCoordinate M (P.co a)) : ∃ x : Tay E (PlainUniversalRing O D J n) R, IsLocalHom x.pt ∧ x.sol = P := by
  simpa only [Pl.co_inj, sol_co] using exists_jet fg h
theorem exists_fg_sm_sol_co {x : Tay E (PlainUniversalRing O D J n) R} (l : IsLocalHom x.pt) : ∃ M : Submodule E.Λ R, M.FG ∧ ∀ N a, IsJetCoordinate (M ⊔ N) (x.sol.co a) :=
  x.fin.imp fun _ h => ⟨h.1, fun _ a => sol_co x a ▸ ⟨Submodule.mem_sup_left (h.2 _), _, (Ser.isLocalHom_iff _).1 l a, x.res _⟩⟩

variable {x : Tay E (PlainUniversalRingEmpty O D n) R} {ζ : R} {z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ}
theorem exists_isLocalHom_sol_eq_of_isNilpotent (l : IsLocalHom x.pt) (h : IsNilpotent ζ) : ∃ u : Tay E (PlainUniversalRing O D Unit n) R, IsLocalHom u.pt ∧ u.sol = ⟨x.sol.toSol, fun _ => ζ, x.sol.r⟩ :=
  let ⟨_, fg, m⟩ := exists_fg_sm_sol_co l
  exists_sol (fg.sup (Submodule.fg_span_singleton ζ)) fun
    | .inl a => m _ (.inl a)
    | .inr (.inl _) => ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self ζ), 0, zero_mem _, (h.map R.r).eq_zero.trans (map_zero _).symm⟩
    | .inr (.inr a) => m _ (.inr (.inr a))

variable (ζ x) in
def turnJet : Tay E (PlainUniversalRingEmpty O D n) R := @Classical.epsilon _ ⟨x⟩ fun y => y.sol = x.sol.turn ζ
theorem sol_turn (l : IsLocalHom x.pt) (h : IsNilpotent ζ) : (turnJet x ζ).sol = x.sol.turn ζ :=
  let ⟨u, _, e⟩ := exists_isLocalHom_sol_eq_of_isNilpotent l h
  Classical.epsilon_spec (p := fun y : Tay E (PlainUniversalRingEmpty O D n) R => y.sol = x.sol.turn ζ) ⟨_, (sol_turnHom u).trans (by rw [e]; rfl)⟩
theorem pt_turn (l : IsLocalHom x.pt) (h : IsNilpotent ζ) (e : x.sol.turn 0 = x.sol) : (turnJet x ζ).pt = x.pt := .symm <| pt_ext l fun a => by
  have : (x.sol.turn 0).map R.r.toRingHom = (x.sol.turn ζ).map R.r.toRingHom := by rw [turn_map, turn_map, map_zero, (h.map _).eq_zero]
  rw [e, ← sol_turn l h] at this
  rw [← sol_co, ← sol_co, ← Pl.co_map, ← Pl.co_map]; exact congrArg (·.co a) this

variable (H) in
structure Space (Q : ∀ R : ArtinLocalAlgebra E.κ, Tay E (PlainUniversalRingEmpty O D n) R → Prop) : Prop where
  loc : ∀ {R x}, Q R x → IsLocalHom x.pt
  j_e : ∀ {R x}, Q R x → ∀ v, (x.sol.j v).e = 0
  map : ∀ {R R' x}, Q R x → ∀ f, Q R' (x.map f)
  lift : ∀ {R R' : ArtinLocalAlgebra E.κ} {x L} {f : R →ₐ[E.κ] R'}, Q R' x → Function.Surjective f → IsPlainLocalData 0 H E.Λ L Empty.elim → L.map f = x.sol.toLoc →
    ∃ y, Q R y ∧ y.map f = x ∧ y.sol.toLoc = L
  turn : ∀ {R x y ζ}, Q R x → y.pt = x.pt → y.sol = x.sol.turn ζ → IsPlainLocalData 0 H E.Λ (x.sol.turn ζ).toLoc Empty.elim → Q R y

variable (H S z R x) in
structure Sols : Prop where
  pt : x.pt = z
  le : plainSolutionIdeal O 0 H S ≤ x.ker

variable (S z R x) in
structure Loose : Prop where
  pt : x.pt = z
  le : plainSolutionIdeal O 0 D.K.G S ≤ (x.comp (toK O D Empty n)).ker
  e : x.sol.toK.toSol = x.sol.toSol

theorem std_zero_K_G : Std D (0 : Exp Empty n) D.K.G := ⟨isAssociativeExponents_zero, .inl rfl⟩
theorem std_zero_F : Std D (0 : Exp Empty n) D.F := ⟨isAssociativeExponents_zero, .inr rfl⟩

theorem Loose.toK (h : Loose S R x z) : Sols S D.K.G R (x.comp (toK O D Empty n)) (z.comp (toK O D Empty n)) := ⟨by rw [Tay.comp_pt, h.pt], h.le⟩
theorem Loose.toSol (h : Loose S R x z) : (x.comp (LocalAtP.toK O D Empty n)).sol.toSol = x.sol.toSol := by rw [sol_comp_toK, h.e]

variable (l : IsLocalHom z) (st : Std D (0 : Exp Empty n) H)
include l st
theorem Sols.isPlainSolution_of_sols (h : Sols S H R x z) : IsPlainSolution 0 H E.Λ S x.sol := by obtain ⟨rfl, h⟩ := h; exact (st.jet_iff x).1 h
theorem Sols.sols_of_isPl (e : x.pt = z) (h : IsPlainSolution 0 H E.Λ S x.sol) : Sols S H R x z := by subst e; exact ⟨rfl, (st.jet_iff x).2 h⟩

theorem Sols.loose (h : Sols S H R x z) : Loose S R x z :=
  have s := h.isPlainSolution_of_sols l st
  ⟨h.pt, fun _ m => h.le (st.plainSolutionIdeal_le_comap_toK m), Sol.ext rfl rfl rfl (funext₂ fun v g => El.ext rfl (s.c_e v g).symm)
    (funext fun g => El.ext rfl (congrArg El.e (s.x g)).symm) rfl (funext fun v => El.ext rfl (s.j_e v).symm)⟩

theorem space_sols (sm : SmoothAt (plainLocalToUniversal O D Empty n) (plainLocalIdeal O D 0 H) (plainSolutionIdeal O 0 H S) (RingHom.ker z)) : Space H (Sols S H · · z) where
  loc h := h.pt ▸ l
  j_e h := (h.isPlainSolution_of_sols l st).j_e
  map h f := ⟨h.pt, h.le.trans (ker_map _ f)⟩
  turn {_ x _ _} h e s k := .sols_of_isPl l st (e.trans h.pt) (s ▸ isPl_turn_of_isPlainLocalData (h.isPlainSolution_of_sols l st) ((isAssociativeExponents_zero.units Pl.uP_mem').map x.f.toRingHom) k)
  lift := by
    rintro R R' x L f ⟨rfl, h⟩ onto k e
    have co {R} (x : Tay E (PlainUniversalRingEmpty O D n) R) (a) : x.f (plainLocalToUniversal O D Empty n (Ser.X O (.inl a))) = x.sol.toLoc.co a := by
      rw [plainLocalToUniversal, Ser.ev_X (by exact fun | .inl a => Pl.uP_mem' (.inl (.loc a)))]; exact (Pl.co_map x.f (uP O D Empty n) (.inl (.loc a))).symm
    have eq : ∀ a, f (Sum.elim L.co Empty.elim a) = x.f (plainLocalToUniversal O D Empty n (Ser.X O a)) := fun | .inl a => by rw [co, ← e, Rep.loc_co_map]; rfl
    have i := loc_comp l (plainLocalToUniversal O D Empty n)
    obtain ⟨u, ⟨pt, hu⟩, -⟩ := Tay.existsUnique (x.pt.comp (plainLocalToUniversal O D Empty n)) (fun a => by rw [← Lat.r_map f, eq]; exact x.res _) k.fg
    rw [← pt] at i
    obtain ⟨y, le, m, rfl⟩ := x.lift sm h onto ((st.jet_loc_iff u).2 (by simpa only [uQ, Rep.loc_map_of, hu, Sum.elim_inl, Sum.elim_inr, Rep.loc_of_co] using k))
      (jet_ext i fun a => (congrArg f (hu a)).trans (eq a))
    exact ⟨y, ⟨congrArg Tay.pt m, le⟩, m, by rw [← Rep.loc_of_co y.sol.toLoc, ← Rep.loc_of_co L]; exact congrArg _ (funext fun a => (co y a).symm.trans (hu (.inl a)))⟩

omit st in
theorem space_loose (sp : Space D.K.G (Sols S D.K.G · · (z.comp (toK O D Empty n)))) : Space D.K.G (Loose S · · z) where
  loc h := h.pt ▸ l
  j_e h _ := by rw [← h.e]; rfl
  map h f := ⟨h.pt, h.le.trans (ker_map _ f), by rw [← sol_comp_toK]; exact (congrArg (Sol.map f) h.toSol :)⟩
  turn {_ x y ζ} h e s k := ⟨e.trans h.pt, (sp.turn (ζ := ζ) h.toK (by simp only [Tay.comp_pt, e]) (by rw [sol_comp_toK, sol_comp_toK, s, toK_turn]) (by rw [sol_comp_toK]; exact k)).le,
    by rw [s]; exact Sol.ext rfl rfl rfl rfl (congrArg Sol.x h.e :) rfl rfl⟩
  lift {R R' x L f} h onto k e := by
    obtain ⟨u, hu, m, rfl⟩ := sp.lift h.toK onto k (by rw [h.toSol, e])
    obtain ⟨s, hs⟩ := f.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 onto)
    replace hs (a) : f (s a) = a := LinearMap.congr_fun hs a
    obtain ⟨M, fg, hM⟩ := exists_fg_sm_sol_co (sp.loc hu)
    obtain ⟨N, fg', hN⟩ := exists_fg_sm_sol_co (x := x) (h.pt ▸ l)
    obtain ⟨y, ly, hy⟩ := exists_sol (P := .of (Sum.elim u.sol.toSol.co fun a => s (x.sol.co (.inr a)))) (fg.sup (fg'.map (s.restrictScalars E.Λ))) (by
      rintro (a | a) <;> rw [Pl.co_of]
      exacts [hM _ (.inl a), ⟨Submodule.mem_sup_right ⟨_, (sup_idem N).le (hN N _).1, rfl⟩, by rw [Sum.elim_inr, ← Lat.r_map f, hs]; exact (hN N _).2⟩])
    have e : y.sol.toSol = u.sol.toSol := by rw [hy]; exact Rep.sol_of_co _
    have eK : y.sol.toK = u.sol.toK := congrArg₂ plain e (Subsingleton.elim _ _)
    have lo := hu.loose (loc_comp l _) std_zero_K_G
    have my : y.map f = x := sol_ext ly (Pl.co_inj.2 fun a => by
      rw [sol_map, Pl.co_map, hy, Pl.co_of]
      obtain a | a := a
      · show f (u.sol.co (.inl a)) = x.sol.toSol.co a
        rw [← Pl.co_map, ← sol_map, m, ← h.toSol]; rfl
      · exact hs _)
    refine ⟨y, ⟨(congrArg Tay.pt my).trans h.pt, ?_, by rw [eK, lo.e, e]⟩, my, by rw [e]⟩
    rw [show y.comp (toK O D Empty n) = u.comp (toK O D Empty n) from sol_ext (loc_comp ly _) (by rw [sol_comp_toK, sol_comp_toK, eK])]; exact lo.le

end ArtinAllFields.EF.LocalAtP.RealPair
