import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.FormalSectionDescent
import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.SheetPermutation
import Gln.GaussianModel.Ramanujan.Laminations.Product.Main

noncomputable section
namespace ArthurParameters.Cut.Orbifold₂
open RamanujanBound Variety Covering Function TensorProduct
variable {k : Type} [Field k] {X Y : Variety k} {Γ V U Ω : Type} [Group Γ] [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
  [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] {p : ℕ} {F : Fld p}

variable (G : Model Y) (D : Y.Covering Γ) in
structure Transfer (g : G.V.G) where
  (u e : G.V.Form)
  u_ne : u.val ≠ 0
  e_ne : e.val ≠ 0
  deg : e.deg = g + u.deg
  map {V : Type} [AddCommGroup V] [Module k V] : (D.comap G.π).Germs (G.V.A ⊗[k] V) → D.Germs (Y.A ⊗[k] V)
  mem {V : Type} [AddCommGroup V] [Module k V] {φ} : φ ∈ (D.comap G.π).formal (G.V.const V) g → map φ ∈ D.formal (Y.const V) (G.ev.deg (g + u.deg))
  spec {V : Type} [AddCommGroup V] [Module k V] {φ} : φ ∈ (D.comap G.π).formal (G.V.const V) g →
    e.val • (D.arrow G.π).back (map φ) = (G.π.ring (G.ev.ring e.val) * u.val) • φ

variable [Y.Projective] [IsDomain Y.A] [Y.Integral] {G : Model Y} {D : Y.Covering Γ}

theorem nonempty_transfer [D.Small] (g) : Nonempty (Transfer G D g) := by
  obtain ⟨h, pol, gen⟩ := G.V.exists_polarises_generated
  obtain ⟨b, faith, P, e, he, n⟩ := ((G.eventually_faithful D.I pol gen g).and <|
    (eventually_pushes G.π (N := G.V.O) D.I (G.V.generic_ideal.symm.trans G.V.generic_eq_bot) pol gen g).and (pol.ample G.V.generic g)).exists
  obtain ⟨u, hu, n'⟩ := gen.nsmul b G.V.generic
  choose! T mem spec using fun (V : Type) [AddCommGroup V] [Module k V] φ (m : φ ∈ (D.comap G.π).formal (G.V.const V) g) =>
    G.exists_push (e := ⟨_, e, he⟩) faith P (smul_mem_formal hu m (add_comm ..))
  rw [generic_eq_bot] at n n'
  exact ⟨⟨_, u, hu⟩, ⟨_, e, he⟩, n', n, rfl, T _, mem _ _, fun m => (spec _ _ m).trans (mul_smul ..).symm⟩

namespace Transfer
variable {g : G.V.G} (T : Transfer G D g)

theorem comm (l : (D.comap G.π).Germs (G.V.A ⊗[k] V) →ₗ[G.V.A] (D.comap G.π).Germs (G.V.A ⊗[k] U)) {φ ψ} (h : φ ∈ (D.comap G.π).formal (G.V.const V) g)
    (h' : l φ ∈ (D.comap G.π).formal (G.V.const U) g) (m : ψ ∈ D.formal (Y.const U) (G.ev.deg (g + T.u.deg)))
    (e : (D.arrow G.π).back ψ = l ((D.arrow G.π).back (T.map φ))) : ψ = T.map (l φ) :=
  G.cancel T.e_ne m (T.mem h') (by rw [e, ← map_smul, T.spec h, T.spec h', map_smul])

variable {φ ψ : (D.comap G.π).Germs (G.V.A ⊗[k] V)} (h : φ ∈ (D.comap G.π).formal (G.V.const V) g)

section
include h

theorem shift (γ) : D.shift γ (T.map φ) = T.map ((D.comap G.π).shift γ φ) :=
  T.comm _ h (shift_mem γ h) (shift_mem γ (T.mem h)) ((D.arrow G.π).shift_back γ _).symm

theorem mapGerms (l : V →ₗ[k] U) : D.mapGerms (l.baseChange _) (T.map φ) = T.map ((D.comap G.π).mapGerms (l.baseChange _) φ) :=
  T.comm _ h (mapGerms_const_mem l h) (mapGerms_const_mem l (T.mem h)) (Arrow.back_mapGerms ..)

theorem smul (c : k) : T.map (c • φ) = c • T.map φ := G.cancel T.e_ne (T.mem (Submodule.smul_mem _ c h)) (Submodule.smul_mem _ c (T.mem h)) <| by
  rw [T.spec (Submodule.smul_mem _ c h), map_smul, smul_comm _ c, smul_comm _ c, T.spec h]

theorem add (h' : ψ ∈ (D.comap G.π).formal (G.V.const V) g) : T.map (φ + ψ) = T.map φ + T.map ψ :=
  G.cancel T.e_ne (T.mem (add_mem h h')) (add_mem (T.mem h) (T.mem h')) (by rw [T.spec (add_mem h h'), map_add, smul_add, smul_add, T.spec h, T.spec h'])

end

variable {g' : G.V.G} (T' : Transfer G D g') {c : G.V.Form}

theorem eq_toGerms (d : g + g' = c.deg) {χ} {v : V} (m : χ ∈ D.formal (Y.const V) (G.ev.deg (g + T.u.deg) + G.ev.deg (g' + T'.u.deg)))
    (e : (T.e.val * T'.e.val) • (D.arrow G.π).back χ =
      (G.π.ring (G.ev.ring T.e.val) * T.u.val * (G.π.ring (G.ev.ring T'.e.val) * T'.u.val)) • (D.comap G.π).toGerms (c.val ⊗ₜ v)) :
    χ = D.toGerms ((G.ev.form (T.u * T'.u * c)).val ⊗ₜ v) := by
  refine G.cancel (e := T.e * T'.e) (mul_ne_zero T.e_ne T'.e_ne) (by convert m using 2; simp [← d]; abel)
    (toGerms_mem (M := Y.const V) (tmul_mem_constDeg (Form.mem _) v)) (e.trans ?_)
  rw [Arrow.back_toGerms, ← map_smul, ← map_smul]
  refine congrArg (fun a => (D.comap G.π).toGerms (a ⊗ₜ[k] v)) (G.ext (G.π.form (G.ev.form T.e) * T.u * (G.π.form (G.ev.form T'.e) * T'.u) * c).mem
    (b := (T.e * T'.e * G.π.form (G.ev.form (T.u * T'.u * c))).val) ?_ (by simp; ring))
  exact (congrArg G.V.deg (by simp [← d, T.deg, T'.deg]; abel)).le (Form.mem _)

theorem mul {R : Type} [Ring R] [Algebra k R] (d : g + g' = c.deg) {φ ψ} (h : φ ∈ (D.comap G.π).formal (G.V.const R) g) (h' : ψ ∈ (D.comap G.π).formal (G.V.const R) g')
    (e : φ * ψ = (D.comap G.π).toGerms (c.val ⊗ₜ 1)) : T.map φ * T'.map ψ = D.toGerms ((G.ev.form (T.u * T'.u * c)).val ⊗ₜ (1 : R)) :=
  T.eq_toGerms T' d (mul_mem_formal (T.mem h) (T'.mem h') rfl) (by rw [Arrow.back_mul, ← smul_mul_smul_comm, T.spec h, T'.spec h', smul_mul_smul_comm, e])

abbrev coordinates (E : (D.comap G.π).Coordinates 𝒞) (T : Transfer G D E.deg) : D.Coordinates 𝒞 where
  U := E.U
  deg := G.ev.deg (E.deg + T.u.deg)
  e B := T.map (E.e B)
  e_mem B := T.mem (E.e_mem B)
  e_sup d := by rw [E.e_sup d, T.add (E.e_mem _) (E.e_mem _)]
  e_shift γ B := by rw [T.shift (E.e_mem _), E.e_shift]

theorem exists_linear (σ : V →ₗ[k] (D.comap G.π).Germs (G.V.A ⊗[k] U)) (mem : ∀ u, σ u ∈ (D.comap G.π).formal (G.V.const U) g) :
    ∃ τ : V →ₗ[k] D.Germs (Y.A ⊗[k] U), ∀ u, τ u = T.map (σ u) :=
  ⟨⟨⟨fun u => T.map (σ u), fun u v => (congrArg T.map (σ.map_add u v)).trans (T.add (mem u) (mem v))⟩,
    fun c u => (congrArg T.map (σ.map_smul c u)).trans (T.smul (mem u) c)⟩, fun _ => rfl⟩

theorem bind_mem {C : X.Covering Γ} {g h} (σ : V →ₗ[k] C.Germs (X.A ⊗[k] U)) (mem : ∀ u, σ u ∈ C.formal (X.const U) h) {φ : C.Germs (X.A ⊗[k] V)}
    (m : φ ∈ C.formal (X.const V) g) : C.bind (σ.liftBaseChange X.A) φ ∈ C.formal (X.const U) (g + h) :=
  Covering.bind_mem (M := X.const V) (N := X.const U) (fun l _ m => constDeg_induction (Q := fun m => σ.liftBaseChange X.A m ∈ C.formal (X.const U) (l + h)) m
    (fun _ m u => smul_mem_formal m (mem u) rfl) fun _ _ a b => by rw [LinearMap.map_add]; exact Submodule.add_mem _ a b) m

theorem smul_bind {C : X.Covering Γ} {σ τ : V →ₗ[k] C.Germs (X.A ⊗[k] U)} {φ ψ : C.Germs (X.A ⊗[k] V)} {a a' b b' : X.A} (e : a • φ = b • ψ)
    (e' : ∀ u, a' • σ u = b' • τ u) : (a * a') • C.bind (σ.liftBaseChange X.A) φ = (b * b') • C.bind (τ.liftBaseChange X.A) ψ := by
  have : a' • σ.liftBaseChange X.A = b' • τ.liftBaseChange X.A :=
    AlgebraTensorModule.ext fun c u => (smul_comm a' c (σ u)).trans ((congrArg (c • ·) (e' u)).trans (smul_comm c b' (τ u)))
  rw [mul_smul, mul_smul, ← bind_smul, ← bind_smul b', ← LinearMap.map_smul, ← LinearMap.map_smul, this, e]

theorem symbols {K : Type} [Field K] {ι : k →+* K} {L : LenCat K} {E : (D.comap G.π).Coordinates 𝒞} (T : Transfer G D E.deg)
    (T' : Transfer G D (c.deg - E.deg)) (S : E.Symbols c ι L F) : Nonempty ((T.coordinates E).Symbols (G.ev.form (T.u * T'.u * c)) ι L F) := by
  obtain ⟨σ, e⟩ := T'.exists_linear S.σ S.σ_mem
  have mem (u) : σ u ∈ D.formal (Y.const S.R) (G.ev.deg (c.deg - E.deg + T'.u.deg)) := by rw [e]; exact T'.mem (S.σ_mem u)
  refine ⟨S.toRandomOps, σ, fun u => (congrArg (D.formal (Y.const S.R)) (by simp; abel)).le (mem u), fun γ u => ?_,
    fun B => T.eq_toGerms T' (add_sub_cancel ..) (bind_mem σ mem (T.mem (E.e_mem B))) ?_⟩
  · rw [e, T'.shift (S.σ_mem _), S.σ_shift, T'.mapGerms (S.σ_mem _)]
  rw [Arrow.back_bind, ← S.σ_e]
  exact smul_bind (T.spec (E.e_mem B)) fun u => by rw [LinearMap.comp_apply, e, T'.spec (S.σ_mem u)]

end Transfer

theorem Model.lamination [D.Small] (L : (D.comap G.π).Lamination 𝒞 F) : Nonempty (D.Lamination 𝒞 F) := by
  have T (g) := (nonempty_transfer (G := G) (D := D) g).some
  have ne {c : G.V.Form} (h : c.val ∉ G.V.torsion G.V.A) (g) : (G.ev.form ((T g).u * (T (c.deg - g)).u * c)).val ∉ Y.torsion Y.A :=
    (G.generic _).not.1 (by rw [← generic_ideal] at h; simpa [generic_eq_bot, Transfer.u_ne] using h)
  refine ⟨(T _).coordinates L.toCoordinates, _, _, G.ev.deg (L.frameDeg + (T L.frameDeg).u.deg), ne L.c_ne L.deg, ne L.c'_ne L.frameDeg,
    fun ι C o => (L.symbols ι C o).elim (Transfer.symbols _ _), fun ι C o => ?_⟩
  obtain ⟨M, e⟩ := L.label ι C o
  rw [← e]
  have one {X : Variety k} (C : X.Covering Γ) (r : M.R) := C.toGerms_mem (M := X.const M.R) (tmul_mem_constDeg X.one_mem r)
  have back (r : M.R) : (D.arrow G.π).back (D.toGerms (1 ⊗ₜ r)) = (D.comap G.π).toGerms (1 ⊗ₜ r) := by rw [Arrow.back_toGerms, map_one]
  exact ⟨{ M with
    frame := (T M.deg).map M.frame
    coord := (T (L.c'.deg - M.deg)).map M.coord
    deg := _
    frame_mem := (T _).mem M.frame_mem
    coord_mem := by convert (T _).mem M.coord_mem using 2; simp; abel
    frame_shift γ := by
      rw [(T _).shift M.frame_mem, M.frame_shift]
      exact ((T _).comm (.mulLeft _ ((D.comap G.π).toGerms (1 ⊗ₜ M.g γ))) M.frame_mem (mul_mem_formal (one _ (M.g γ)) M.frame_mem (zero_add _))
        (mul_mem_formal (one _ (M.g γ)) ((T _).mem M.frame_mem) (zero_add _)) (by rw [Arrow.back_mul, back]; rfl)).symm
    coord_shift γ := by
      rw [(T _).shift M.coord_mem, M.coord_shift]
      exact ((T _).comm (.mulRight _ ((D.comap G.π).toGerms (1 ⊗ₜ M.g γ⁻¹))) M.coord_mem (mul_mem_formal M.coord_mem (one _ (M.g γ⁻¹)) (add_zero _))
        (mul_mem_formal ((T _).mem M.coord_mem) (one _ (M.g γ⁻¹)) (add_zero _)) (by rw [Arrow.back_mul, back]; rfl)).symm
    frame_coord := Transfer.mul _ _ (add_sub_cancel ..) M.frame_mem M.coord_mem M.frame_coord
    coord_frame := by rw [mul_comm (T M.deg).u]; exact Transfer.mul _ _ (sub_add_cancel ..) M.coord_mem M.frame_mem M.coord_frame }, rfl⟩

theorem Pre.Covers.isLamination {C : X.Covering Γ} [L : C.IsLamination 𝒞] [D.Small] {r : Pre X Y} (h : r.Covers C D) (inj : Injective r.ring) :
    D.IsLamination 𝒞 := by
  have := L.projective
  have := L.integral
  have dom (s : X.Form) (m : r.ring s.val ∈ Y.generic.ideal) : s.val ∈ X.generic.ideal := (map_eq_zero_iff _ inj).1 (Y.generic_eq_bot.le m) ▸ zero_mem _
  obtain ⟨G, onto⟩ := r.exists_graph dom
  obtain ⟨γ, e⟩ := h.gauge
  let f : (relabelledCovering (D.comap G.π) fun x => γ (G.π.pt x) (G.f.pt x)).Hom C := ⟨G.f, (D.hom _).mem_Z.trans (h.mem_Z (G.rel _)), fun z l =>
    (mul_assoc ..).trans (inv_mul_eq_of_eq_mul (e _ _ _ _ (G.rel _) (G.rel _) ((D.hom _).mem_Z.1 z) (G.π.pt_mono l) (G.f.pt_mono l)))⟩
  have : f.Linear := G.linear_f
  exact ⟨‹_›, ‹_›, r.weakLefschetz_of_birational dom h.mem_Z L.weakLef, ‹_›, L.entropy, fun F _ => ((IsLamination.of_hom 𝒞 f onto).large F).imp fun _ =>
    .imp_right fun H F l => (H F l).elim fun L => (of_relabelledCovering L).elim G.lamination⟩

end ArthurParameters.Cut.Orbifold₂
