import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Nef.FrameConjugation
import Gln.GaussianModel.Ramanujan.Lifting.FrobeniusRootWeight

noncomputable section

namespace ArthurParameters.Nef

open RamanujanBound Start CategoryTheory Limits Variety Covering GrMod LeafTransversalData Filter Topology

variable {k : Type} [Field k] [PerfectField k] {X : Variety k} [X.Projective] [X.Integral] {p : ℕ} [Fact p.Prime] [CharP k p] {Γ Ω : Type} [Group Γ]
  {C : X.Covering Γ} [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] {F : Fld p}

variable {E : C.Operands 𝒞} {c c' : X.Form} {d : X.G} {D : LenCat k} (S : ∀ e, Framed E c c' d (iterateFrobeniusInv k p e) ((p ^ e : ℕ) ^ X.dim)⁻¹ D F) (W : D)

def seed : Seed p X E.letters.U ((c * c').deg - E.letters.deg) (fun e => (S e).D') fun e => (S e).R where
  W e := (S e).T.obj W
  ρ e := (appRing _ W).comp (S e).ρ
  ρ_algebraMap e c := (S e).ρ_algebraMap c W
  op e := (S e).op
  op_mem e := (S e).op_mem
  size := len W
  len_W e := ((S e).T.scales.len_obj W).trans (inv_mul_eq_div ..)

section
variable {W} {W' W'' : D} (f f' : W ⟶ W')

def seedMap : (seed S W).sheaf ⟶ (seed S W').sheaf := (seed S W).hom (seed S W') fun e => (S e).T.map f

theorem seedMap_id : seedMap S (𝟙 W) = 𝟙 _ := (congrArg (Seed.hom _ _) (funext fun e => (S e).T.map_id W)).trans (seed S W).hom_id

theorem seedMap_comp (g : W' ⟶ W'') : seedMap S (f ≫ g) = seedMap S f ≫ seedMap S g :=
  (congrArg (Seed.hom _ _) (funext fun e => (S e).T.map_comp f g)).trans (Seed.hom_comp (S' := seed S W') _ _)

theorem seedMap_add : seedMap S (f + f') = seedMap S f + seedMap S f' :=
  (congrArg (Seed.hom _ _) (funext fun e => (S e).T.map_add)).trans (Seed.hom_add _ _)

theorem seedMap_smul (a : k) : seedMap S (a • f) = a • seedMap S f :=
  (congrArg (Seed.hom _ _) (funext fun e => (S e).T.map_smul a f)).trans (Seed.hom_smul _ a)

theorem rank_seedMap (g) : rank ((seedMap S f).app g) = X.rootSections p g * rank f :=
  eq_limUnder_mul ((Seed.tendsto_rank_hom (S := seed S W) (S' := seed S W') fun e => (S e).T.map f).congr fun e =>
    (congrArg _ (rank_map (S e).T.toFunctor f)).trans (by ring))

end

def colour (B : 𝒞) : (seed S W).sheaf ⟶ (seed S W).sheaf := Seed.hom _ _ fun e => (seed S W).ρ e ((S e).col B)

theorem rules : SetRules (colour S W) where
  top := by simp only [colour, Standard.col_top, map_one]; exact Seed.hom_id _
  inf A B := by simp only [colour, Standard.col_inf, map_mul]; exact Seed.hom_comp _ _
  sup h := by simp only [colour, Standard.col_sup _ h, map_add]; exact Seed.hom_add _ _

variable (sm : X.SmoothAlong C.I) (hc : (c * c').val ∉ X.torsion X.A) (ne : C.Z.Nonempty)

include ne in
theorem seed_obeys : E.LevelsSatisfyRelations (seed S W).levels := obeyed S (A := (seed S W).coefficients) (fun _ => rfl) ne

theorem act_seedMap {W W' : D} (f : W ⟶ W') (z m) :
    (seedMap S f).el ((E.act _ (seed_obeys S W ne)).ρ z m) = (E.act _ (seed_obeys S W' ne)).ρ z ((seedMap S f).el m) := by
  obtain ⟨z, rfl⟩ := (E.alg (c * c') p).onto z
  rw [E.act_q, E.act_q]
  exact Seed.action_hom (S := seed S W) (S' := seed S W') _ rfl (fun e r => (NatTrans.naturality ((S e).ρ r) f).symm) z m

theorem exists_colouring [(seed S W).sheaf.RegularNear C.Z] : ∃ K : (seed S W).sheaf.Colouring C 𝒞, ∀ V B,
    (E.operators p sm hc).ActsAs (E.act _ (seed_obeys S W ne)) V B (K.e V B).el.hom ∧
      (∀ z, Commute ((seed S W).sheaf.secEnd V.V ((E.act _ (seed_obeys S W ne)).ρ z)) (K.e V B).el.hom) ∧
        ∀ g, K.euler V B g = 𝒞.mass B * V.V.rootEuler p g * len W := by
  choose i H using exists_conjugate sm S (A := (seed S W).coefficients) (fun _ => rfl) hc (seed_obeys S W ne)
  replace H (V B) := H V B (colour S W B) ((seed S W).frac_hom _)
  obtain ⟨K, e, euler⟩ := Operators.exists_colouring (rules S W) i (fun V B => (H V B).1) fun V B => (seed S W).rank_tensor V.V fun e => (S e).rank_col W B
  refine ⟨K, fun V B => ⟨e V B ▸ (H V B).1, e V B ▸ (H V B).2, fun g => ?_⟩⟩
  rw [euler, mul_assoc]; exact congrArg _ (eq_limUnder_mul ((seed S W).tendsto_euler sm V.supp_subset g))

include ne in
theorem nonempty_start : Nonempty ((E.operators p sm hc).Start p D (.ultra (hyperfilter ℕ) fun e => (S e).D')) := by
  have near (W) : (seed S W).sheaf.RegularNear C.Z := (seed S W).regularNear sm
  exact start_of_sheaves (E.operators p sm hc) (fun W => (seed S W).sheaf) (seedMap S) (fun _ => seedMap_id S) (seedMap_comp S) (seedMap_add S) (seedMap_smul S) (rank_seedMap S)
    (fun W _ => Seed.act_algebraMap) (fun W => (seed S W).good) (fun W => (seed S W).deep) (fun W => (seed S W).flatOn sm)
    (fun W => (E.act _ (seed_obeys S W ne))) (act_seedMap S ne) fun W => exists_colouring S W sm hc ne

end ArthurParameters.Nef

namespace RamanujanBound.Variety.Covering.Laminates

open Lift LeafTransversalData Filter Topology

variable {k : Type} [Field k] [PerfectField k] {P : Variety k} [P.Projective] [P.Integral] {p : ℕ} [Fact p.Prime] [CharP k p] {Γ Ω : Type} [Group Γ]
  {π : P.Covering Γ} [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] {F : Fld p} (Λ : π.Laminates 𝒞 F) (lef : P.WeakLefschetz₃ π.I)

include Λ lef

theorem exists_start (sm : P.SmoothAlong π.I) :
    ∃ O : π.Operators 𝒞, (∀ s : List P.Form, P.RegularSeq P.A (s.map Form.val) → P.RegularSeq O.B (s.map Form.val)) ∧
      ∀ D : LenCat k, D.Over F → ∃ D' : LenCat k, D'.Over F ∧ Nonempty (O.Start p D D') := by
  obtain ⟨s, x, hs, H⟩ := ArthurParameters.Nef.exists_framed lef Λ
  have ne := mul_ne (mul_ne (s := s) (fun h => hs (generic_le x (P.generic_ideal ▸ h))) Λ.c_ne) Λ.c'_ne
  refine ⟨Λ.operators p sm ne, fun _ => ArthurParameters.Nef.Ops.regularSeq _, fun D o => ?_⟩
  have S (e) := (H (Start.iterateFrobeniusInv k p e) ((p ^ e : ℕ) ^ P.dim)⁻¹ (by positivity) D o).some
  exact ⟨_, .ultra _ fun e => (S e).lies, ArthurParameters.Nef.nonempty_start S sm ne lef.nonempty⟩

variable [sm : π.Smooth]

theorem tends_rootEuler : Tends p π.Z (fun n => (P.frobenius p n).push P.O) (·.euler 0) (·.rootEuler p 0) := fun _ z V o => by
  obtain ⟨_, _, -, H⟩ := ArthurParameters.Nef.exists_framed lef Λ
  obtain ⟨W, one⟩ := exists_unit (k := k) F
  have S (e) := (H (Start.iterateFrobeniusInv k p e) ((p ^ e : ℕ) ^ P.dim)⁻¹ (by positivity) _ (F.spaces_over k)).some.toStandard
  have := o.finite
  have t := (Start.seed S W).tendsto_euler sm.out (V := V) (Covering.onClosure z o).supp_subset 0
  simp only [show (Start.seed S W).size = 1 from one, mul_one] at t
  exact (tendsto_nhds_limUnder ⟨_, t⟩).congr fun _ => by simp [div_eq_inv_mul]

theorem isWeight_rootEuler : IsWeight π.Z fun V : P.Mod => V.rootEuler p 0 := (tends_rootEuler Λ lef).isWeight isRoots_push upper (isWeight_euler upper)

theorem additive_rootEuler : Variety.IsAdditive π.Z fun V : P.Mod => V.rootEuler p 0 := by
  obtain ⟨χ, add, val⟩ := (isWeight_rootEuler Λ lef).exists_additive
  have a (n) := (isAdditive_euler π.Z 0).tensor .of_finite ((isRoots_push (p := p) (π := π)).flat n)
  have e {V : P.Mod} (o : V.IsCoherentSupportedIn π.Z) : V.rootEuler p 0 = χ V := Tendsto.limUnder_eq <| by
    refine o.induction (fun N n => by simp [(a _).null n, add.null n]) (fun x m g => ?_) fun _ _ _ o e u v => ?_
    · simpa [val x (o.supp m) _ (x.over.twist g), div_eq_inv_mul] using tends_rootEuler Λ lef x (o.supp m) _ (x.over.twist g)
    · simpa only [(a _).ext o e, add.ext o e, Int.cast_add, add_div] using u.add v
  exact ⟨fun n => (e (.of_null n)).trans (add.null n), fun f g o i x s => by
    rw [e o, e (o.left ⟨f, g, i, x, s⟩), e (o.right ⟨f, g, i, x, s⟩), add.exact f g o i x s]⟩

end RamanujanBound.Variety.Covering.Laminates
