import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Arc.Basic
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.InitialPoints
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.RaisingLemmas
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.InitialPoints.Tower
noncomputable section
namespace ArtinAllFields.EisensteinLadder.ArcFlags
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃ PowerSeries
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R R' Ω Γ : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing R'] [Field Ω]
  {Th : Theory E O} {n m : ℕ} {A : Set (Place p)} {S : F.Lev}

theorem inCharts (z : Sd F O n) {P : GPt F n z.B} (h : IsLocPt (.std F A) S P) (t : P.t = 0) (e : ∀ i g, z.χ i g = P.χ i g) : z.InCharts := fun w d => by
  obtain ⟨v, g, rfl⟩ : ∃ (v : F.Prime) (g : F.G), (g : 𝔾 p) • v.place = w := let ⟨g, hg, e⟩ := F.prime_eq_iff.1 (F.prime_place (F.prime w)).symm; ⟨_, ⟨g, hg⟩, e⟩
  replace d : Deep v := by simpa [Deep] using d.smul (inv_mem g.2)
  refine ⟨g * frob v * g⁻¹, (isFrob_frob v).smul g.2, fun j => (MulAut.conj g).surjective.forall.2 fun τ m => ?_⟩
  let J := Ideal.span {Sds.lk z j (frob v)} * maximalIdeal z.B
  suffices Sds.lk z j τ ∈ J by
    obtain ⟨c, a, b⟩ := Ideal.mem_span_singleton_mul.1 this
    rw [← Sds.lk_conj_eq j g τ, ← Sds.lk_conj_eq j g (frob v), mul_comm] at b
    exact ⟨c, a, b.symm⟩
  have lk (g) : P.χ j.castSucc g - P.χ j.succ g = Sds.lk z j g * z.χ j.succ g := by simp [← e, Sds.lk, sub_mul, ← Units.val_mul]
  let N := ((Ideal.Quotient.mk J).toMonoidHom.comp ((Units.coeHom _).comp (z.χ j.castSucc / z.χ j.succ))).ker
  have mem (g) : g ∈ N ↔ P.χ j.castSucc g - P.χ j.succ g ∈ J := by
    rw [lk, Ideal.mul_unit_mem_iff_mem _ (Units.isUnit _)]; exact Ideal.Quotient.mk_eq_one_iff_sub_mem _
  have cl : IsClosed (N : Set F.G) := by
    rw [show (N : Set F.G) = {g | P.χ j.castSucc g - P.χ j.succ g ∈ J} from Set.ext mem]
    simp only [← Submodule.Quotient.mk_eq_zero J]
    exact (((h.cont_y j.castSucc j.castSucc).sub (h.cont_y j.succ j.succ)).map J.mkQ).isClosed_zero
  have pw (y : Mat n z.B) (k i) : opow P.t y k i i = y i i ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [opow_succ, pow_succ, ← ih]; exact Lo.map_omul_diag₂ (.id z.B) t ..
  have ta : tau v ∈ N := by
    simp only [mem, GPt.χ, h.chart v d, Frame.deg_std, pow_one, Matrix.add_apply, Matrix.one_apply_eq, add_sub_add_left_eq_sub, orderPolyShift, Matrix.sum_apply, Matrix.smul_apply, pw,
      ← Finset.sum_sub_distrib, ← smul_sub, Matrix.sub_apply]
    exact sum_mem fun k _ => Ideal.mul_mem_mul_rev (Ideal.mem_span_singleton.2 (.trans ⟨_, (sub_sub_sub_cancel_right ..).trans (lk _)⟩ (sub_dvd_pow_sub_pow ..)))
      (by simpa [GPt.coord, Frame.o] using h.mem (.η v k))
  exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).1 ((Subgroup.mem_map_iff_mem (K := N) F.G.subtype_injective).1
    ((isTau_tau d.not_wild).1.I_le d.1 (H := N.map F.G.subtype) (cl.isCompact.image continuous_subtype_val).isClosed ⟨_, ta, rfl⟩ ⟨Place.conj_mem_I_smul.1 m, τ.2⟩))

variable (σ : Site Th n A S)

structure Over (f : σ.𝒜.A →+* R) (x : Pt O (S.Tor (n + 2)) R) : Prop where
  t : ∀ j, f (σ.𝒜.P.t j) = 0
  torus : σ.𝒜.P.ToTorus (.std F A) S (algebraMap O _) f x
  order : (σ.𝒜.P.map f).InOrder S x.chr ⊥

variable {σ} in
theorem Over.eq {f : σ.𝒜.A →+* R} {g : R →+* R'} {x y} (h : Over σ f x) (k : Over σ (g.comp f) y) : y = x.map g := by
  refine (σ.isLocPt.existsUnique_torus σ.Γ.ready.deep (algebraMap O _) (g.comp f) _ (k.torus.chars σ.isLocPt.p_mem).1.roots).unique ⟨k.torus, fun _ _ _ _ => rfl⟩
    ⟨h.torus.map g, fun w m d i => ?_⟩
  exact (congrArg g (sub_eq_zero.1 (h.order w m d i))).trans (sub_eq_zero.1 (k.order w m d i)).symm

theorem over_sum (z : Sd F O (n + 1)) (f : σ.𝒜.A →+* z.B) [IsLocalHom f] (i : f.comp (algebraMap O _) = z.ι) (t : (σ.𝒜.P.map f).t = 0)
    (e : ∀ i g, z.χ i g = (σ.𝒜.P.map f).χ i g) : (∀ i, S.Has (z.χ i)) ∧ Over σ f (Pt.ofChr z.ι (S.sum z.χ)) :=
  ((σ.isLocPt.map f).toTorus_sum σ.Γ.ready.deep z.ι t z.χ e).elim fun h ⟨a, b⟩ =>
    ⟨h, congrFun t, (σ.isLocPt.toTorus_comp σ.Γ.ready.deep f (.id _)).1 (by rwa [i]), by rwa [Pt.chr_ofChr _ (Desc.small h)]⟩

theorem exists_zero : ∃ (z : Sd F O (n + 1)) (q : σ.𝒜.A →+* z.B), Function.Surjective q ∧ RingHom.ker q = σ.𝒜.AugmentationIdealModP ∧ q.comp (algebraMap O _) = z.ι ∧
    (σ.𝒜.P.map q).t = 0 ∧ (∀ i g, z.χ i g = (σ.𝒜.P.map q).χ i g) ∧ z.pt S = σ.Γ.x.centre := by
  obtain ⟨B, _, _, q, su, k⟩ := EisensteinContinuation₃.Sh.exists_completeNoetherianLocal_quotient (le_maximalIdeal σ.isPrime_I0.ne_top)
  have := IsLocalHom.of_surjective q su
  have : (RingHom.ker q).IsPrime := k ▸ σ.isPrime_I0
  have : IsDomain B := (q.quotientKerEquivOfSurjective su).symm.toMulEquiv.isDomain
  have : CharP B p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast q p).symm.trans (k.ge (InitialPoints₂.p_mem _)))
  have t : q ∘ σ.𝒜.P.t = 0 := funext fun j => k.ge (InitialPoints₂.t_mem _ j)
  let z : Sd F O (n + 1) := ⟨q.comp (algebraMap O _), fun i => MonoidHom.toHomUnits ⟨⟨fun g => q ((σ.𝒜.P.x g).y i i), by simp [σ.isLocPt.one]⟩,
    by simp [σ.isLocPt.mul, Lo.map_omul_diag₂ q t]⟩, fun i g => by simpa [GPt.coord, Frame.o] using map_nonunit q _ (σ.isLocPt.mem (.y g i i))⟩
  refine ⟨z, q, su, k, rfl, t, fun _ _ => rfl, ?_⟩
  have kc := (InitialPoints₂.ker_res σ.Γ.c).trans (σ.Γ.cmp.comap.trans (InitialPoints₂.I0_eq _).symm)
  obtain ⟨g, e⟩ : ∃ g : B →+* _, g.comp q = (residue _).comp σ.Γ.c := ⟨_, q.liftOfSurjective_comp su ⟨_, k.trans_le kc.ge⟩⟩
  have o : Over σ (g.comp q) ((σ.Γ.x.map σ.Γ.j).map (residue _)) := by
    rw [e]; exact ⟨fun j => kc.ge (InitialPoints₂.t_mem _ j), σ.Γ.sends.torus.map _, fun w m d i => (residue_eq_zero_iff _).2 (σ.Γ.sends.order w m d i)⟩
  refine ((congrArg RingHom.ker ((over_sum σ z q rfl t fun _ _ => rfl).2.eq o)).trans (RingHom.ker_comp_of_injective _ ((injective_iff_map_eq_zero g).2
    (su.forall.2 fun a h => k.ge (kc.le ((RingHom.congr_fun e a).symm.trans h)))))).symm.trans ?_
  exact Ideal.ext fun a => (residue_eq_zero_iff _).trans (isUnit_map_iff σ.Γ.j (σ.Γ.x a)).not

theorem exists_sd (H : Hyp Th n) : ∃ z : Sd F O (n + 1), z.IsAt S ∧ z.InCharts ∧ z.pt S = σ.Γ.x.centre ∧
    ∀ V, S ≤ V → z.IsAt V → ∃ τ : Site Th n A V, τ.Γ.x.centre ≤ z.pt V := by
  obtain ⟨z, q, su, -, i, t, e, c⟩ := exists_zero σ
  have := IsLocalHom.of_surjective q su
  have has := (over_sum σ z q i t e).1
  refine ⟨z, ⟨c ▸ chainPt σ, has⟩, inCharts z (σ.isLocPt.map q) t e, c, fun V le h => ?_⟩
  obtain ⟨τ⟩ := Site.nonempty H (ready_mono σ.Γ.ready (h.deep.deepLE le) h.large fun w m _ => (h.subset m).imp fun g k => ⟨k.1, fun f => by
    obtain ⟨r, pos, o⟩ := ((S.desc (z.χ 0 / z.χ 1)).isOfFinOrder f).exists_pow_eq_one
    rw [S.desc_toCl (Sds.has_div has 0 1)] at o
    exact zero_ne_one (k.2 (div_eq_one.1 (Units.ext (Sds.eq_one_of_pow (Sds.div_one_mem z 0 1 g) pos.ne' (congrArg Units.val o)))))⟩)
  obtain ⟨z', q', su', k', i', t', e', c'⟩ := exists_zero τ
  have := IsLocalHom.of_surjective q' su'
  obtain ⟨y, ⟨_, hy⟩, -⟩ := τ.existsUnique_hom (P := σ.𝒜.P) ⟨σ.isLocPt.1.mono le, σ.isLocPt.2, σ.isLocPt.3⟩
  rw [← hy] at t e
  have o := (over_sum τ z (q.comp y.toRingHom) ((congrArg q.comp y.comp_algebraMap).trans i) t e).2
  obtain ⟨g, e⟩ : ∃ g : z'.B →+* z.B, g.comp q' = q.comp y.toRingHom := ⟨_, q'.liftOfSurjective_comp su' ⟨q.comp y.toRingHom, by
    rw [k', InitialPoints₂.I0_eq]; exact Ideal.span_le.2 (Set.range_subset_iff.2 (Fin.cases (by simp) o.t))⟩⟩
  rw [← e] at o
  exact ⟨τ, c'.ge.trans fun a m => (DFunLike.congr_fun ((over_sum τ z' q' i' t' e').2.eq o) a).trans ((congrArg g m).trans g.map_zero)⟩

end ArtinAllFields.EisensteinLadder.ArcFlags
