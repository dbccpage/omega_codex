import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation.WildBalancedCondition
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
namespace ArtinAllFields.EF.MC.GreenLemmaOverField.ChebotarevFrobenius
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Module Matrix Tate Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} {Λ k ι σ : Type} [CommRing Λ] [Field k] [Algebra Λ k] [Fintype ι] [DecidableEq ι]
  [Fintype σ] {T : F.Lev} {r : MatRep F.G ι k} {ρ : MatRep F.G ι Λ} {q : F.Prime} {c : Conds B F ι k} {u : B.PrimesAboveP F.K} {d : Form u.K.fixingSubgroup ι k}
attribute [local irreducible] Tate.pair

theorem represent {W Y I : Type} [AddCommGroup W] [Module k W] [AddCommGroup Y] [Module k Y] (P : W →ₗ[k] Y →ₗ[k] k) (_ : FiniteDimensional k Y)
    (c : I → W →ₗ[k] k) (d : W →ₗ[k] k) (h : ∀ x, (∀ i, c i x = 0) → (∀ y, P x y = 0) → d x = 0) : ∃ y, ∀ x, (∀ i, c i x = 0) → P x y = d x := by
  let L := LinearMap.ker (LinearMap.pi c)
  obtain ⟨y, e⟩ := (LinearMap.dualAnnihilator_ker_eq_range_flip (B := P ∘ₗ L.subtype)).le
    ((Submodule.mem_dualAnnihilator (d ∘ₗ L.subtype)).2 fun x z => h x (congrFun (LinearMap.mem_ker.1 x.2)) (LinearMap.congr_fun (LinearMap.mem_ker.1 z)))
  exact ⟨y, fun x z => LinearMap.congr_fun e ⟨x, funext z⟩⟩

theorem tames_set (T : F.Lev) : IsPrimeSet F.K (tames T) := T.isLevel.1.diff (isLevel_pPlaces _).stable

theorem mem_H1 {S Z b} : b ∈ ρ.H1 Λ S Z k ↔ IsSymbol Λ (ρ.base k).lin (inertiaOff F.G S) Z b :=
  ⟨fun h => IsSymbol.map h .id fun g x => (matVec_map_algebraMap (R' := k) (ρ g) x).symm,
    fun h => h.map (π' := ρ.tensor k) .id fun g x => matVec_map_algebraMap (R' := k) (ρ g) x⟩

omit [Fintype ι] [DecidableEq ι] in
theorem mem_sat {h} : h ∈ Annihilation.sat c ↔ ∀ i, (c.glue i).val h = 0 := by
  simp only [Annihilation.mem_sat, Conds.glue, Annihilation.val_push, Sigma.forall]

def inn (v : B.PrimesAboveP F.K) (s : v.K.fixingSubgroup) : Tate.Loc F.K.toSubgroup (B.place v.emb) := ⟨_, Annihilation.loc_mem_D v s, (B.loc F.K v.emb s).2⟩

variable (ρ d) in
def lf : (ρ.base k).localOneCocycles Λ (B.place u.emb) →ₗ[k] k := Annihilation.lin d ∘ₗ LinearMap.funLeft k _ (inn u) ∘ₗ Submodule.subtype _

theorem localForm_eq_dual_pairing (cyc : ∀ v, d.val (fun g => (cpt ρ u g).map (algebraMap Λ k) *ᵥ v - v) = 0) {x : (ρ.base k).localOneCocycles Λ (B.place u.emb)} {h : F.G → ι → k}
    (e : x.1 - Tate.loc _ h ∈ (ρ.base k).localOneCoboundaries (B.place u.emb)) : lf ρ d x = d.val fun s => h (B.loc F.K u.emb s) := by
  obtain ⟨v, e⟩ := e
  have := congrArg (Annihilation.lin d ∘ₗ LinearMap.funLeft k _ (inn u)) e
  rw [map_sub] at this
  exact sub_eq_zero.1 (this.symm.trans (cyc v))

theorem spanned (h : ∀ x, (∀ i, lf ρ (c u i) x = 0) → lf ρ d x = 0) : Spanned (algebraMap Λ k) (cpt ρ u) (c u) d := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (mem_span_of_iInf_ker_le_ker (L := fun i => lf ρ (c u i)) (K := lf ρ d)
    fun x m => h x ((Submodule.mem_iInf _).1 m))
  obtain ⟨e, ce, he⟩ := Annihilation.exists_inv u
  have ei (s) : e (inn u s) = s := e.eq_symm_apply.1 (Subgroup.inclusion_injective inf_le_right (he s).symm)
  refine ⟨a, funext fun z => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, ∀ d, lf ρ d x = d.on (algebraMap Λ k) (cpt ρ u) z := by
    refine ⟨⟨_, IsContCocycle.transport z.2 e.toMonoidHom ce (J' := ∅) nofun ((Algebra.linearMap Λ k).compLeft ι) fun g x => ?_⟩,
      fun d => congrArg d.val (funext fun s => congrArg (algebraMap Λ k ∘ z.1 ·) (ei s))⟩
    have : cpt ρ u (e g) = ρ (toK g) := congrArg ρ ((he _).symm.trans (by rw [e.symm_apply_apply]))
    exact funext fun i => ((algebraMap Λ k).map_mulVec (cpt ρ u (e g)) x i).trans (by rw [this]; rfl)
  simp [← hx, ← ha]

variable [IsCNL Λ]

theorem complex (F : Fld E) : TotallyComplex F.K.toSubgroup := E.complex.mono F.le

theorem pair_triv (rep : r.IsRep Λ T.set) {w x y} (hy : y ∈ (r.tate Λ).cocycles Λ T.set) (h : x ∈ r.localOneCoboundaries w) : Tate.pair Λ x (Tate.loc w y) = 0 := by
  obtain ⟨x, rfl⟩ := h
  exact (rep.isTate w).pair_cobd x (loc_mem hy w)

theorem global (rep : r.IsRep Λ T.set) {v : σ → Place p} (hv : IsReps F.K (pPlaces p) v) (x : ∀ i, r.localOneCocycles Λ (v i))
    (z : ∀ y ∈ (r.tate Λ).cocycles Λ T.set, ∑ i, Tate.pair Λ (x i).1 (Tate.loc (v i) y) = 0) :
    ∃ h ∈ r.cocycles Λ T.set, h ∈ trivialOn r.lin (tames T) ∧ ∀ i, (x i).1 - Tate.loc (v i) h ∈ r.localOneCoboundaries (v i) := by
  obtain ⟨n, w, hw⟩ := (tames_set T).exists_reps
  obtain ⟨h, m, e⟩ := exists_global (complex F) T.isLevel (Selmer.reps_sum (isLevel_pPlaces _).stable T.isLevel.2 hv hw) rep
    (Sum.rec x fun _ => 0) fun y hy => (Fintype.sum_sum_type _).trans
      ((congrArg₂ (· + ·) (z y hy) (Finset.sum_eq_zero fun i _ => pair_triv rep (w := w i) hy (zero_mem _))).trans (add_zero 0))
  exact ⟨h, m, (mem_trivialOn_iff m hw).2 fun i => ((r.localOneCoboundaries (w i)).sub_mem_iff_right (zero_mem _)).1 (e (.inr i)), fun i => e (.inl i)⟩

theorem recip (rep : r.IsRep Λ T.set) {v : σ → Place p} (hv : IsReps F.K (pPlaces p) v) (fr : Fresh q T) {h y}
    (hh : h ∈ r.cocycles Λ (T.set ∪ q.place.prime F.G)) (tr : h ∈ trivialOn r.lin (tames T)) (hy : y ∈ (r.tate Λ).cocycles Λ T.set) :
    ∑ i, Tate.pair Λ (Tate.loc (v i) h) (Tate.loc (v i) y) = -(h (tau q) ⬝ᵥ y (frob q)) := by
  obtain ⟨n, w, hw⟩ := (tames_set T).exists_reps
  have d := fr.deep.marked
  have out : q.place ∉ T.set := mt T.mem_primes.2 fr.notMem
  have new : Lines.IsNew F.K T.set fun _ : Unit => ⟨q.place, tau q, frob q⟩ := ⟨fun _ => d, fun _ => out, fun _ _ _ _ _ => rfl⟩
  have sum := sum_pair (complex F) (ArtinSoluble.Bundle.level T.isLevel _) (ArtinSoluble.C.Gal.LineConditions.reps_new T.isLevel.stable
    (Selmer.reps_sum (isLevel_pPlaces _).stable T.isLevel.2 hv hw) new) (rep.mono Set.subset_union_left)
    (MatRep.cocycles_mono (Set.union_subset_union_right _ (Set.iUnion_const _).ge) hh) (MatRep.cocycles_mono Set.subset_union_left hy)
  have tm (i) := pair_triv rep hy ((mem_trivialOn_iff hh hw).1 tr i)
  obtain ⟨ψ⟩ := padicHom_nonempty (A := Λ) rep.p_mem
  have dp : ψ (q.place.tame (tau q)) • Tate.pair Λ (Tate.loc q.place h) (Tate.loc q.place y) =
      md Λ (h (tau q)) (r.tate Λ (tau q) *ᵥ y (frob q)) - md Λ (h (frob q)) (r.tate Λ (frob q) *ᵥ y (tau q)) :=
    (rep.isTate q.place).pair_deep (loc_mem hh _) (loc_mem hy _) (τ := ⟨_, C.Gal.LineConditions.τ_loc d⟩) (φ := ⟨_, C.Gal.LineConditions.φ_loc d⟩) d (q.place.I_le_D.trans fr.split) ψ
  have un : tau q ∈ inertiaOff F.G T.set := ⟨_, out, d.isTau.1.1⟩
  rw [(isTau_tau fr.deep.not_wild).2 (q.place.I_le_D.trans fr.split), map_one, one_smul, md_eq_dotProduct, md_eq_dotProduct, (rep.tate T.isLevel.2).unr _ un,
    IsContCocycle.unr hy _ un] at dp
  obtain ⟨f, hf⟩ : ∃ f : Place p → k, ∀ w, Tate.pair Λ (Tate.loc w h) (Tate.loc w y) = f w := ⟨_, fun _ => rfl⟩
  simp only [hf] at sum tm dp ⊢
  exact eq_neg_of_add_eq_zero_left (by simpa [tm, dp] using sum)

variable [B.Over F.G] [PComplete p Λ] (rep : ρ.IsRep Λ T.set) (ne : (tames T).Nonempty) (cyc : IsCycles (algebraMap Λ k) ρ c) (nz : xi (algebraMap Λ k) ρ T c ≠ 0)
include rep ne cyc nz

theorem no_class {h} (hh : h ∈ (ρ.base k).cocycles Λ T.set) (tr : h ∈ trivialOn (ρ.base k).lin (tames T)) (s : h ∈ Annihilation.sat c) :
    h ∈ LinearMap.range (cobd (ρ.base k).lin) := by
  obtain ⟨n, w, hw⟩ := (tames_set T).exists_reps
  choose x hx using fun i => tr _ (hw.mem i)
  obtain ⟨b, hb, e⟩ := IsContCocycle.exists_symbol hh (rep.base k).cobd (v := w) (Z := tames T)
    (fun z => ⟨fun m => let ⟨i, g, a, e⟩ := hw.surj z m; ⟨i, ⟨g, a⟩, e⟩, fun ⟨i, g, e⟩ => e ▸ (tames_set T).stable g g.2 _ (hw.mem i)⟩)
    (fun i j g => hw.inj i j g g.2) x hx
  obtain ⟨i, -⟩ := hw.surj _ ne.some_mem
  obtain rfl : b = 0 := by_contra fun z => nz ((xi_eq_zero rep ne cyc (hw.mem i)).2 ⟨b, mem_H1.2 hb, z, mem_sat.1 (by
    simp only [e]; exact (Annihilation.sat c).sub_mem s (y := cobd (ρ.base k).lin (x i)) (Annihilation.mem_sat.2 fun v j => cyc v j (x i)))⟩)
  exact ⟨x i, funext fun g => (sub_eq_zero.1 (e i i g).symm).symm⟩

theorem exists_dual (cy : ∀ v, d.val (fun g => (cpt ρ u g).map (algebraMap Λ k) *ᵥ v - v) = 0) : ∃ y ∈ ((ρ.base k).tate Λ).cocycles Λ T.set,
    (y ∈ LinearMap.range (cobd ((ρ.base k).tate Λ).lin) → Spanned (algebraMap Λ k) (cpt ρ u) (c u) d) ∧
    ∀ q, Fresh q T → ∀ h ∈ (ρ.base k).cocycles Λ (T.set ∪ q.place.prime F.G), h ∈ trivialOn (ρ.base k).lin (tames T) → h ∈ Annihilation.sat c →
      d.val (fun s => h (B.loc F.K u.emb s)) = -(h (tau q) ⬝ᵥ y (frob q)) := by
  classical
  have R := rep.base k
  let W (v : B.PrimesAboveP F.K) := (ρ.base k).localOneCocycles Λ (B.place v.emb)
  obtain ⟨P, hP⟩ : ∃ P : (∀ v, W v) →ₗ[k] ((ρ.base k).tate Λ).cocycles Λ T.set →ₗ[k] k, ∀ x y, P x y = ∑ v, Tate.pair Λ (x v).1 (Tate.loc (B.place v.emb) y.1) :=
    ⟨(pairAll R fun v : B.PrimesAboveP F.K => B.place v.emb).compl₂ (locAll T.set Λ _ _), fun _ _ => pairAll_apply R _ _⟩
  obtain ⟨y, hy⟩ := represent P (Selmer.finite_cocycles (complex F) T.isLevel (R.tate T.isLevel.2))
    (fun i : MC.Idx B F ι => lf ρ (c i.1 i.2) ∘ₗ .proj i.1) (lf ρ d ∘ₗ .proj u) fun x a b => by
      obtain ⟨h, m, tr, e⟩ := global R (B.isReps F.K) x fun y m => (hP x ⟨y, m⟩).symm.trans (b _)
      obtain ⟨t, rfl⟩ := no_class rep ne cyc nz m tr (Annihilation.mem_sat.2 fun v i => (localForm_eq_dual_pairing (cyc v i) (e v)).symm.trans (a ⟨v, i⟩))
      exact (localForm_eq_dual_pairing cy (e u)).trans (cy t)
  simp only [hP, Sigma.forall, LinearMap.comp_apply, LinearMap.proj_apply] at hy
  refine ⟨y.1, y.2, fun ⟨t, e⟩ => spanned fun x z => ?_, fun q fr h m tr s =>
    (hy (fun v => ⟨_, loc_mem m _⟩) (Annihilation.mem_sat.1 s)).symm.trans (recip R (B.isReps F.K) fr m tr y.2)⟩
  have := hy (Pi.single u x) fun v i => by
    obtain rfl | n := eq_or_ne v u
    · rw [Pi.single_eq_same, z]
    · rw [Pi.single_eq_of_ne n, map_zero]
  rw [Pi.single_eq_same, ← e] at this
  exact this.symm.trans (Finset.sum_eq_zero fun v _ => (R.isTate _).pair_cobd' (Pi.single (M := fun v => W v) u x v).2 t)

end ArtinAllFields.EF.MC.GreenLemmaOverField.ChebotarevFrobenius
