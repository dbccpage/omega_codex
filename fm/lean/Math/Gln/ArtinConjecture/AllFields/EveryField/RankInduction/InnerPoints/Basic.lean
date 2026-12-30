import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints.RigidFlags
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GaloisDerivations
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.TangentVectors
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.InnerPoints
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Ideal.Quotient TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {O R B : Type} [CommRing O] [IsScal p O] [CommRing R] [CommRing B] {E : ImagQuad p} {F : Fld E} {n : ℕ} {S : F.Lev}

theorem exists_span {G : Type} {x : G → Mat n R} {𝔶 : Ideal R} (q : 𝔶.IsPrime) (h : SpansAt x ⊤ 𝔶) : ∃ u ∉ 𝔶, ∀ m : Mat n R, u • m ∈ Submodule.span R (.range x) := by
  obtain ⟨u, hu, H⟩ := h
  generalize Submodule.span R (.range x) = N at H
  have : ⟨𝔶, q⟩ ∉ Module.support R ((_ ⧸ N) ⧸ (𝔶 • ⊤ : Submodule R (_ ⧸ N))) := Module.notMem_support_iff'.2 <|
    (Submodule.mkQ_surjective _).forall.2 <| N.mkQ_surjective.forall.2 fun m => ⟨u, hu, (Submodule.Quotient.mk_eq_zero _).2 <| by
      have := Submodule.mem_map_of_mem (f := N.mkQ) (H m trivial)
      rwa [Submodule.map_sup, N.mkQ_map_self, bot_sup_eq, Submodule.map_smul'', Submodule.map_top, N.range_mkQ] at this⟩
  rw [Module.support_quotient] at this
  obtain ⟨u, a, b⟩ := SetLike.not_le_iff_exists.1 fun l => this ⟨Module.mem_support_iff_of_finite.2 l, subset_refl (𝔶 : Set R)⟩
  exact ⟨u, b, fun m => (Submodule.Quotient.mk_eq_zero _).1 (Module.mem_annihilator.1 a (N.mkQ m))⟩

theorem map_smul' (f : R →+* B) (a : R) (m : Mat n R) : f.mapMatrix (a • m) = f a • f.mapMatrix m := by ext; simp

theorem span_top {G k : Type} [Field k] (f : R →+* k) {x : G → Mat n R} {t : Fin n → R} (ht : ∀ i j, f (wt t i j) ≠ 0) {u} (hu : f u ≠ 0)
    (h : ∀ m : Mat n R, u • m ∈ Submodule.span R (.range x)) : Submodule.span k (.range fun g => f.mapMatrix (toMat t (x g))) = ⊤ := by
  refine (Submodule.eq_top_iff_forall_basis_mem (Matrix.stdBasis ..)).2 fun ⟨i, j⟩ => (Submodule.smul_mem_iff _ (mul_ne_zero (ht i j) hu)).1 ?_
  let l : Mat n R →ₛₗ[f] Mat n k := LinearMap.comp (σ₂₃ := f) ⟨⟨f.mapMatrix, map_add _⟩, map_smul' f⟩ (toMatLin t)
  have : Submodule.span R (.range x) ≤ (Submodule.span k (.range fun g => f.mapMatrix (toMat t (x g)))).comap l :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun g => Submodule.mem_comap.2 (Submodule.subset_span ⟨g, rfl⟩))
  have : f.mapMatrix (toMat t (u • .single i j 1)) ∈ Submodule.span k (.range fun g => f.mapMatrix (toMat t (x g))) := this (h (.single i j 1))
  convert this using 1
  ext a b; by_cases e : i = a ∧ j = b <;> simp [Matrix.stdBasis_eq_single, toMat_apply, e]

theorem wt_notMem {𝔭 : Ideal R} [q : 𝔭.IsPrime] {t : Fin n → R} (h : ∀ j, t j ∉ 𝔭) (i j) : wt t i j ∉ 𝔭 :=
  𝔭.primeCompl.prod_mem fun l _ => by split_ifs; exacts [h l, q.one_notMem]

theorem det_unit (f : R →+* B) [IsLocalHom f] (t) {g : El n R} (e : g.map f = 1) : IsUnit (toMat t g.y).det :=
  .of_map f _ (by simp [f.map_det, map_toMat, show g.y.map f = 1 from congrArg El.y e])

theorem frame_unit (v) : IsUnit (toMat (uS O F n).t ((uS O F n).j v).y) := (Matrix.isUnit_iff_isUnit_det _).2 <|
  det_unit (residue _) _ (Rep.eq_one.2 fun a => (Rep.val_map _ _ a).trans ((residue_eq_zero_iff _).2 (Rep.universalSolution_coord_mem_maximalIdeal (.j v a))))

theorem sol_mk {I : Ideal (𝒰 O F n)} [IsCNL (_ ⧸ I)] (l : sols O n S ≤ I) : IsSol S ((uS O F n).map (Ideal.Quotient.mk I)) :=
  have := FlaggedLoci.local_mk (O := O) I
  (sols_le_ker (mkₐ O I)).1 (l.trans Ideal.mk_ker.ge)

section
variable {φ : 𝒰 O F n →+* R} (l : sols O n S ≤ RingHom.ker φ)
include l

theorem mat_eq (a b : Mat n (𝒰 O F n)) (e : a.map (Ideal.Quotient.mk (sols O n S)) = b.map (Ideal.Quotient.mk _)) :
    φ.mapMatrix (toMat (uS O F n).t a) = φ.mapMatrix (toMat (uS O F n).t b) := by
  ext i j; simp [toMat_apply, (RingHom.sub_mem_ker_iff φ).1 (l (Ideal.Quotient.eq.1 (congrFun₂ e i j)))]

theorem rep_ker {g : F.G} (m : ↑g ∈ EisensteinLadder.pKer S) : φ.mapMatrix ((uS O F n).mat g) = 1 := by
  have := FlaggedLoci.local_mk (O := O) (sols O n S)
  have := (FlaggedLoci.analyticLocalRing_of_isLocalHom (mkₐ O (sols O n S))).loc
  refine (mat_eq l _ 1 ((congrArg El.y ((sol_mk le_rfl).pKer ?_ (fun a => ?_) m)).trans (by simp))).trans (by simp)
  · simpa only [map_natCast] using map_nonunit (algebraMap O (_ ⧸ sols O n S)) _ IsScal.p_mem
  · rw [Rep.sol_co_map]; exact fun u => Rep.universalSolution_coord_mem_maximalIdeal (O := O) a (.of_map (mkₐ O (sols O n S)) _ u)

def rep : F.G →* Mat n R := ⟨⟨fun g => φ.mapMatrix ((uS O F n).mat g), rep_ker l (EisensteinLadder.pKer S).one_mem⟩, fun g h => by
  simp only [← map_mul, Sol.mat, ← toMat_orderMul]
  exact mat_eq l _ _ ((congrArg El.y ((sol_mk le_rfl).rep.mul g h)).trans (map_orderMul ..).symm)⟩

theorem rep_apply (g) : rep l g = φ.mapMatrix ((uS O F n).mat g) := rfl

theorem rep_frame (v : WildPrime F) (g : Dec v.1) : SemiconjBy (φ.mapMatrix (toMat (uS O F n).t ((uS O F n).j v).y))
    (φ.mapMatrix (toMat (uS O F n).t ((uS O F n).c v g).y)) (rep l g) := by
  simp only [SemiconjBy, rep_apply, ← map_mul, Sol.mat, ← toMat_orderMul]
  exact mat_eq l _ _ (by rw [map_orderMul, map_orderMul]; exact congrArg El.y ((sol_mk le_rfl).frame v g).symm)

theorem rep_chart (v : TamePrime F) : rep l (tau v.1) = 1 + ∑ i, φ ((uS O F n).η v i) • (rep l (frob v.1) - 1) ^ i.1 := by
  have e t η (y : Mat n (𝒰 O F n)) : toMat t (1 + orderPolyShift t η y) = 1 + ∑ i, η i • (toMat t y - 1) ^ i.1 := by
    simp only [← Ot.mat_of, orderPolyShift, map_add, map_sum, map_smul, Ot.of_opow, map_pow, map_sub, Ot.of_one, map_one]
  refine (mat_eq l _ (1 + orderPolyShift (uS O F n).t ((uS O F n).η v) ((uS O F n).x (frob v.1)).y) (((sol_mk le_rfl).chart v).trans ?_)).trans ?_
  · simp [Matrix.map_add, map_orderPolyShift, Sol.map, Loc.map]
  · simp only [e, map_add, map_one, map_sum, map_smul', map_pow, map_sub, rep_apply, Sol.mat]
end

theorem data_X (c) : data O F n (Ser.X O c) = (uS O F n).dat.co c := by rw [← map_data, Rep.dat_co_map, uT, Rep.dat_co_of]
theorem data_δ (v g i) : data O F n ((uT O F n).δ v g i) = (uS O F n).δ v g i := congrArg (·.δ v g i) (map_data (O := O) (F := F) (n := n))

theorem cont_conj {G : Type} [TopologicalSpace G] {x : G → El n R} (c : ∀ a : ElementCoordinate n, IsCont R fun g => a.val (x g)) (t k k') (a : ElementCoordinate n) :
    IsCont R fun g => a.val (groupLaw₂ t (groupLaw₂ t k (x g)) k') := by
  let C : Subalgebra R (G → R) := { carrier := {f | IsCont R f}, add_mem' := IsCont.add, mul_mem' := IsCont.mul, algebraMap_mem' := IsCont.const }
  let f := algebraMap R C
  refine IsCont.congr (a.val (groupLaw₂ (f ∘ t) (groupLaw₂ (f ∘ t) (k.map f) (ElementCoordinate.of fun a => ⟨_, c a⟩)) (k'.map f))).2 fun g => ?_
  let e : C →+* R := (Pi.evalRingHom _ g).comp C.val.toRingHom
  refine (Rep.val_map e _ a).symm.trans ?_
  rw [map_groupMul, map_groupMul, ← Rep.of_val (El.map e (ElementCoordinate.of _)), ← Rep.of_val (x g)]
  simp only [Rep.val_map, Rep.val_of]; rfl

theorem exists_frames {P : Sol F n R} (s : IsSol S P) (k : WildPrime F → El n R) (u : ∀ v, IsUnit (TriangularMonoid.of P.t (k v))) :
    ∃ c, IsSol S { P with c := c, j := fun v => groupLaw₂ P.t (P.j v) (k v) } ∧ ∀ v g, groupLaw₂ P.t (k v) (c v g) = groupLaw₂ P.t (P.c v g) (k v) := by
  choose u e using u
  choose k' e' using fun v => (TriangularMonoid.of P.t).surjective ↑(u v)⁻¹
  have inj := (TriangularMonoid.of P.t).injective
  refine ⟨fun v g => groupLaw₂ P.t (groupLaw₂ P.t (k' v) (P.c v g)) (k v), ⟨⟨s.chr, fun v => ⟨inj ?_, fun g h => inj ?_, cont_conj (s.comp v).cont _ _ _⟩, fun v g m => ?_⟩,
    s.rep, s.unr, s.chart, s.η_zero, fun v g => inj ?_⟩, fun v g => inj (by simp [← e, e', mul_assoc])⟩
  · simp [← e, e', (s.comp v).one]
  · simp [← e, e', (s.comp v).mul, mul_assoc]
  · have : groupLaw₂ P.t (k' v) (k v) = 1 := inj (by simp [← e, e'])
    exact ⟨by simpa [toMat_orderMul, s.tors v g m] using congrArg (fun x => (toMat P.t x.y).det) this, fun j => by simpa [s.tors v g m] using congrArg (·.a P.t j) this⟩
  · dsimp only; rw [← groupMul_assoc, s.frame]; simp [← e, e', mul_assoc]

variable [Algebra O B] {f : 𝒰 O F n →ₐ[O] B} {d : 𝒰 O F n →ₗ[O] B} (hd : d ∈ Tan f (sols O n S))
include hd

theorem exists_ringHom_dualNumber (ι : B →+* R) : ∃ φ : 𝒰 O F n →+* DualNumber R, sols O n S ⊓ RingHom.ker f ≤ RingHom.ker φ ∧ (∀ r, (φ r).fst = ι (f r)) ∧ ∀ r, (φ r).snd = ι (d r) :=
  ⟨.mk' ⟨⟨fun r => inl (ι (f r)) + inr (ι (d r)), by simp [FlaggedLoci.tan_one hd]⟩, fun a b => by ext <;> simp [hd.1, mul_comm]⟩ fun a b => by ext <;> simp,
    fun r m => by simp [RingHom.mk', hd.2 r m.1, RingHom.mem_ker.1 m.2], by simp [RingHom.mk']⟩

theorem move_frames [IsCNL B] [IsLocalHom f] (l : sols O n S ≤ RingHom.ker f) (x : WildPrime F → Mat n B) :
    ∃ d' ∈ Tan f (sols O n S), (∀ r, d' (data O F n r) = d (data O F n r)) ∧
      ∀ v g i j, d' (((uS O F n).c v g).y i j) = d (((uS O F n).c v g).y i j) + algebraCommutator (f ∘ (uS O F n).t) (((uS O F n).c v g).y.map f) (x v) i j := by
  have := FlaggedLoci.isCNL_dualNumber (B := B)
  obtain ⟨φ, _, h₁, h₂⟩ := FlaggedLoci.exists_dual hd
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom φ
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom f
  obtain ⟨π, _, hπ⟩ : ∃ π : DualNumber B →+* B, IsLocalHom π ∧ ∀ a, a.fst = π a := ⟨(fstHom B B B).toRingHom, ⟨fun _ => isUnit_iff_isUnit_fst.2⟩, fun _ => rfl⟩
  have s := (sols_le_ker φ).1 fun r m => TrivSqZeroExt.ext ((h₁ r).trans (l m)) ((h₂ r).trans (hd.2 r m))
  obtain ⟨k, one, hk⟩ : ∃ k : WildPrime F → El n (DualNumber B), (∀ v, (k v).map π = 1) ∧ ∀ v, (k v).y = 1 + (x v).map inr :=
    ⟨fun v => ⟨1 + (x v).map inr, 0⟩, fun v => by ext <;> simp [Matrix.one_apply, -DualNumber.inr_eq_smul_eps, ← hπ (inr _)], fun _ => rfl⟩
  obtain ⟨Q, s, red, dat, e⟩ : ∃ Q : Sol F n (DualNumber B), IsSol S Q ∧ Q.map π = ((uS O F n).map φ).map π ∧ Q.dat = ((uS O F n).map φ).dat ∧
      ∀ v g, groupLaw₂ ((uS O F n).map φ).t (k v) (Q.c v g) = groupLaw₂ ((uS O F n).map φ).t (((uS O F n).map φ).c v g) (k v) := by
    generalize (uS O F n).map φ = P at s
    obtain ⟨c, s, e⟩ := exists_frames s k fun v => (TriangularMonoid.isUnit_iff _).2 ⟨det_unit π _ (one v), fun j => .of_map π _ (by rw [Rep.map_a, one]; simp)⟩
    have red v g : (c v g).map π = (P.c v g).map π := by simpa [map_groupMul, one] using congrArg (El.map π) (e v g)
    exact ⟨_, s, by simp [Sol.map, Loc.map, red, map_groupMul, one], rfl, e⟩
  have co a : π (Q.co a) = f (Ser.X O a) := by rw [← Rep.sol_co_map, red, Rep.sol_co_map, Rep.sol_co_map, uS, Rep.sol_co_of, ← hπ, h₁]
  obtain ⟨ψ, rfl⟩ : ∃ ψ : 𝒰 O F n →ₐ[O] DualNumber B, (uS O F n).map ψ = Q := ⟨_, Sol.map_hom fun a u => Ser.X_mem (O := O) a (.of_map f _ (co a ▸ u.map π))⟩
  have k₁ r : (ψ r).fst = f r := AlgHom.congr_fun (Ser.hom_ext f ((fstHom O B B).comp ψ) fun a => by rw [← co, Rep.sol_co_map, uS, Rep.sol_co_of, ← hπ]; rfl).symm r
  have : IsLocalHom ψ := ⟨fun r u => .of_map f _ (k₁ r ▸ isUnit_iff_isUnit_fst.1 u)⟩
  refine ⟨(sndHom B B).restrictScalars O ∘ₗ ψ.toLinearMap, ⟨fun a b => by simp [k₁, mul_comm (f b)], fun r m => congrArg snd ((sols_le_ker ψ).2 s m)⟩,
    fun r => ?_, fun v g i j => ?_⟩
  · have := Rep.local_comp ψ (data O F n)
    rw [← h₂]
    refine congrArg snd (AlgHom.congr_fun (Ser.hom_ext (ψ.comp (data O F n)) (φ.comp (data O F n)) fun c => ?_) r)
    simp only [AlgHom.comp_apply, data_X, ← Rep.dat_co_map]
    exact congrArg (·.co c) (((uS O F n).dat_map ψ.toRingHom).symm.trans (dat.trans ((uS O F n).dat_map φ.toRingHom)))
  have c a b c : (cst (φ ∘ (uS O F n).t) a b c).fst = cst (f ∘ (uS O F n).t) a b c := by rw [hπ, map_cst]; simp only [Function.comp_def, ← hπ, h₁]
  have := congrArg (fun x => (x.y i j).snd) (e v g)
  simp only [groupMul_y_eq_algebraMul, hk, add_orderMul, orderMul_add, one_orderMul, orderMul_one] at this
  rw [algebraCommutator, Matrix.sub_apply, add_sub, eq_sub_iff_add_eq]
  simpa [Sol.map, Loc.map, -DualNumber.inr_eq_smul_eps, orderMul_apply, snd_sum, c, k₁, h₁, h₂] using this

end ArtinAllFields.EF.RankInduction₂.InnerPoints
