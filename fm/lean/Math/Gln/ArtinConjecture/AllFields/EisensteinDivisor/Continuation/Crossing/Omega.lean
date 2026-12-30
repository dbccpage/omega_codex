import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Crossing.SimplePole
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.CrossingDeformations
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)} {A B R R' : Type} [CommRing A] [IsCNL A] [CommRing B] [IsCNL B] [CommRing R] [CommRing R']
  {𝒜 : Base O (n + 1) b S} {z : Point 𝒜.A}
open scoped PlainPoints

section
variable (𝒱 : View (Th := Th) T j 𝒜 z.ker)

abbrev gen : Pt O (T.Tor (n + 2)) 𝒱.C := (𝒱.σ.δ.map 𝒱.e.φ).map 𝒱.k

theorem chain_gen : EisensteinLadder.IsChainPt (gen 𝒱).centre := by
  rw [Pt.centre_map]; exact ⟨𝒱.σ.f1, 𝒱.σ.deep, 𝒱.σ.large, 𝒱.e.sheet.on.near.seed, 𝒱.e.chain⟩

theorem chain_head : EisensteinLadder.IsChainPt ((gen 𝒱).pull (head T (j + 1) _)).centre :=
  ⟨𝒱.σ.f1, 𝒱.σ.deep, 𝒱.σ.large, (Sh.near_head (.of_complete (chain_gen 𝒱).seed) PlainPoints.lle).seed, fun a c e => by
    rw [Sh.ratios_head _ PlainPoints.lle]; exact (chain_gen 𝒱).chain _ _ e⟩

theorem sep_gen : ∀ w ∈ T.primes, Deep w → (𝒜.P.map (𝒱.c.comp 𝒱.f)).Sep w := InitialPoints₂.sep 𝒱.sends 𝒱.le (𝒱.ready.toOk.mono 𝒱.le 𝒱.σ.deep) (chain_gen 𝒱).seed.seed

theorem above_gen : (𝒜.P.map (𝒱.c.comp 𝒱.f)).Above (gen 𝒱) := by
  have e : (InitialPoints₂.pt (𝒱.c.comp 𝒱.f)).ker = I0 _ b S := (InitialPoints₂.ker_res ((𝒱.c.comp 𝒱.f).comp 𝒜.ι)).trans (ContinuationLifting.comap_I0 𝒱)
  have ok := 𝒱.ready.toOk
  have s := 𝒱.ready.seed _ e
  have : (InitialPoints₂.pt (𝒱.c.comp 𝒱.f)).pt.Spans := (s.spans ok).1
  exact InitialPoints₂.above 𝒱.sends 𝒱.le 𝒱.σ.deep (sep_gen 𝒱) 𝒱.fam.hypU this
end

structure OmegaModPData (𝒱 : View (Th := Th) S j 𝒜 z.ker) : Type 1 where
  (R C : Type)
  [ringR : CommRing R] [ringC : CommRing C] [localR : IsLocalRing R] [localC : IsLocalRing C] [dom : IsDomain R] [noeth : IsNoetherianRing C]
  (q : 𝒱.W →+* R) (h : 𝒱.σ.Λ →+* R) (c : R →+* C) (k : 𝒱.C →+* C) (g : 𝒱.e.D →+* C)
  [lq : IsLocalHom q] [lh : IsLocalHom h] [lk : IsLocalHom k] [lg : IsLocalHom g]
  onto : Function.Surjective q
  ker : RingHom.ker q = 𝒱.𝔱
  inj : Function.Injective c
  cq : ∀ w, c (q w) = k (𝒱.c w)
  gρ : ∀ x, g (𝒱.e.ρ x) = k (𝒱.k x)
  hq : ∀ x w, 𝒱.ω x = Ideal.Quotient.mk _ w → h x = q w

theorem nonempty_omega (𝒱 : View (Th := Th) S j 𝒜 z.ker) : Nonempty (OmegaModPData 𝒱) := by
  have pr := ContinuationLifting.prime_𝔱 𝒱
  have := ContinuationLifting.prime_I0 𝒱
  have s := Ideal.Quotient.mk_surjective (I := 𝒱.𝔱)
  have s' := Ideal.Quotient.mk_surjective (I := 𝒱.𝔱.map 𝒱.c)
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top ((Ideal.map_mono (ContinuationLifting.𝔱_le 𝒱)).trans 𝒱.max.le))
  have := IsLocalRing.of_surjective' _ s
  have := IsLocalRing.of_surjective' _ s'
  have l := IsLocalHom.of_surjective _ s
  have l' := IsLocalHom.of_surjective _ s'
  have le : 𝒱.σ.I ⊔ 𝒱.σ.subsequentParameterIdeal ≤ RingHom.ker 𝒱.σ.π := by
    rw [𝒱.σ.ker, Spot.I, Spot.subsequentParameterIdeal, ← Ideal.map_sup]
    exact le_sup_of_le_left <| le_sup_of_le_right <| Ideal.map_mono <| le_sup_of_le_right <|
      sup_le (le_iSup₂_of_le j.succ le_rfl le_rfl) (biSup_mono fun _ => le_of_lt)
  obtain ⟨g, hg⟩ : ∃ g : 𝒱.e.D →+* _, ∀ x, g (𝒱.e.ρ x) = (Ideal.Quotient.mk (𝒱.𝔱.map 𝒱.c)).comp 𝒱.k x := by
    refine ⟨𝒱.e.ρ.liftOfSurjective 𝒱.e.onto ⟨(Ideal.Quotient.mk _).comp 𝒱.k, ?_⟩, fun _ => RingHom.liftOfRightInverse_comp_apply ..⟩
    rw [𝒱.e.ker, Ideal.map_le_iff_le_comap]
    refine fun x m => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.map_mono le_sup_right ?_)
    simpa only [map_zero, sub_zero] using 𝒱.comm x 0 (by rw [RingHom.mem_ker.1 (le m), map_zero, map_zero])
  exact ⟨{
    R := _, C := _, q := _, onto := s, ker := Ideal.mk_ker, k := Ideal.Quotient.mk (𝒱.𝔱.map 𝒱.c), g, gρ := hg
    h := (Ideal.Quotient.factor (T := 𝒱.𝔱) le_sup_right).comp 𝒱.ω, c := Ideal.quotientMap _ 𝒱.c Ideal.le_comap_map
    inj := Ideal.quotientMap_injective' (CollisionDescent.comap_map_of_dense 𝒱.comap_pow 𝒱.dense pr (ContinuationLifting.𝔱_le 𝒱)).le
    cq := fun _ => rfl, hq := fun x w e => congrArg (Ideal.Quotient.factor (T := 𝒱.𝔱) le_sup_right) e
    lg := ⟨𝒱.e.onto.forall.2 fun x u => (𝒱.k_local.1 _ (l'.1 _ (by rwa [hg] at u))).map _⟩
    lh := @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ ⟨Ideal.Quotient.mk_surjective.forall.2 fun x u => (l.1 x u).map _⟩ 𝒱.ω_local }⟩

namespace OmegaModPData
attribute [instance] ringR ringC localR localC dom noeth lq lh lk lg
variable {𝒱 : View (Th := Th) S j 𝒜 z.ker} (o : OmegaModPData 𝒱) {y : Ideal 𝒱.W}

def x : Pt O (S.Tor (n + 2)) o.R := (𝒱.σ.δ.map 𝒱.σ.π).map o.h
def f : 𝒜.A →+* o.R := o.q.comp 𝒱.f

theorem mem_map (le : 𝒱.𝔱 ≤ y) {w} : o.q w ∈ y.map o.q ↔ w ∈ y := by
  rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ o.onto, o.ker, sup_of_le_left le]

theorem image_eq (le : 𝒱.𝔱 ≤ y) : 𝒱.image y = (y.map o.q).comap o.h := Ideal.ext fun x => by
  obtain ⟨w, e⟩ := Ideal.Quotient.mk_surjective (𝒱.ω x)
  rw [View.image, Ideal.mem_comap, Ideal.mem_comap, o.hq _ _ e.symm, ← e, o.mem_map le, Ideal.mem_quotient_iff_mem (le_sup_right.trans le)]

theorem ch (x) : o.c (o.h (𝒱.σ.π x)) = o.k (𝒱.k (𝒱.e.φ x)) := by
  obtain ⟨w, e⟩ := Ideal.Quotient.mk_surjective (𝒱.ω (𝒱.σ.π x))
  rw [o.hq _ _ e.symm, o.cq, eq_comm, ← RingHom.sub_mem_ker_iff]
  refine Ideal.map_le_iff_le_comap.2 (fun w m => ?_) (𝒱.comm _ _ e.symm)
  rw [Ideal.mem_comap, RingHom.mem_ker, ← o.cq, RingHom.mem_ker.1 (o.ker.ge (Ideal.mem_sup_right m)), map_zero]

theorem gψ : o.g.comp 𝒱.e.ψ = o.c.comp o.h := RingHom.ext <| 𝒱.σ.onto.forall.2 fun x => by simp only [RingHom.comp_apply, ← 𝒱.e.comm, o.gρ, o.ch]
theorem x_map : o.x.map o.c = (gen 𝒱).map o.k := RingHom.ext fun _ => o.ch _
theorem f_map : o.c.comp o.f = o.k.comp (𝒱.c.comp 𝒱.f) := RingHom.ext fun _ => o.cq _
theorem p_zero : (p : o.R) = 0 := map_natCast o.q p ▸ o.ker.ge (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
theorem t_zero {l} (h : j ≤ l) : o.f (𝒜.P.t l) = 0 := o.ker.ge (Ideal.mem_sup_right (Ideal.subset_span ⟨l, h, rfl⟩))

theorem torus : 𝒜.P.ToTorus b S (algebraMap O _) o.f o.x :=
  CollisionDescent.torus_of_map 𝒜.isLocPt 𝒱.σ.deep o.inj (by rw [o.x_map, o.f_map]; exact 𝒱.sends.torus.map _)
theorem above : (𝒜.P.map (o.c.comp o.f)).Above (o.x.map o.c) := by rw [o.x_map, o.f_map]; exact above_local (above_gen 𝒱) o.k
theorem t_mem (l) : o.f (𝒜.P.t l) ∈ maximalIdeal _ := fun u => o.above.t_mem l (u.map o.c)

theorem order : (𝒜.P.map o.f).InOrder S o.x.chr ((maximalIdeal _).comap o.c) := fun w m d i => by
  have := map_nonunit o.k _ (𝒱.sends.order w m d i)
  rw [map_sub, ← Pt.coe_chr_map, ← o.x_map, GPt.χ_map, ← RingHom.comp_apply, ← o.f_map] at this
  rw [Ideal.mem_comap, map_sub]; exact this

theorem order' : (𝒜.P.map o.f).InOrder S o.x.chr (maximalIdeal _) := fun w m d i u => o.order w m d i (u.map _)

theorem residue_eq {a} : residue _ (o.f a) = 0 ↔ z.f a = 0 :=
  (residue_eq_zero_iff _).trans <| (isUnit_map_iff o.q _).not.trans (SetLike.ext_iff.1 𝒱.centre a)

theorem residue_χ {a c g} : residue _ (o.f (𝒜.P.χ a g) - o.f (𝒜.P.χ c g)) = 0 ↔ (z.comap 𝒜.ι).pt.χ a g = (z.comap 𝒜.ι).pt.χ c g := by
  rw [← map_sub, o.residue_eq, map_sub]; exact sub_eq_zero

variable {V : Finset F.Prime} {i r : Fin (n + 2)} (sp : (z.comap 𝒜.ι).Special V i r)
include sp

theorem sep {w} (m : w ∈ S.primes) (d : Deep w) (n : w ∉ V) : (𝒜.P.map o.f).Sep w := fun _ _ ne => (residue_ne_zero_iff_isUnit _).1 fun e =>
  ne (ContinuationLifting.eq_of_apart sp.le (sp.apart w m n) (collides_of_frob sp.le d (o.residue_χ.1 e)))

theorem exists_tail (l) : ∃ a ∈ S.U, tail o.x l a ∣ o.f (𝒜.P.t l) ∧ ∀ l, o.f (𝒜.P.t l) ∣ tail o.x l a := by
  obtain ⟨a, m, one, ne⟩ := sp.unit l
  choose γ e res using fun l => 𝒜.isLocPt.torus_cut 𝒱.σ.deep o.torus o.t_mem o.order' l m.1 fun w d => (em _).imp (one w) (o.sep sp w.2 d)
  refine ⟨a, m.1, (e l).dvd.trans (((residue_ne_zero_iff_isUnit _).1 ?_).mul_right_dvd.2 dvd_rfl), fun l => ⟨_, e l⟩⟩
  rw [res]; exact tripleAt_ne (y := ⟨(residue _).comp o.f⟩) (z := z) (P := 𝒜.P) (Ideal.ext fun _ => o.residue_eq) ne

theorem t_dvd (l : Fin j) : o.h ((PlainPoints.pt 𝒱.fam).t l) ∣ o.f (𝒜.P.t (l.castLE j.2.le)) := by
  obtain ⟨a, m, d, -⟩ := o.exists_tail sp (l.castLE j.2.le)
  have ab := 𝒱.fam.above
  have ord : (PlainPoints.pt 𝒱.fam).InOrder S (PlainPoints.low 𝒱.σ).chr (maximalIdeal _) := fun w m _ i => Ideal.Quotient.eq.1 <|
    above_loc ab (fun v => EisensteinLadder.Lo.uni_map (𝒱.fam.pt.uni v) _) _ (fun l _ => Ideal.Quotient.eq_zero_iff_mem.2 (ab.t_mem l)) m (frob_mem w)
  obtain ⟨γ, e, -⟩ := 𝒱.fam.pt.torus_cut 𝒱.σ.deep 𝒱.fam.torus ab.t_mem ord l m fun w d => .inr (sep_of_chain 𝒱.fam.pt 𝒱.fam.torus ab.t_mem ord (chain_low _) w.2 d)
  refine ((map_dvd o.h ⟨γ, e⟩).trans (dvd_of_eq ?_)).trans d
  rw [map_sub, map_one, ← Pt.map_pull, Pt.chr_pull, tail, x, Pt.coe_chr_map _ o.h]
  refine congrArg (fun u : 𝒱.σ.Λˣ => o.h u - 1) <| (MonoidHom.div_mem_ker_iff _).1 <| Subgroup.pi_mem_of_mulSingle_mem _ fun k => ?_
  rw [Pi.div_apply, Sh.head_apply]
  by_cases lt : k.1 < j + 1; · simp [lt, Fin.le_def]
  rw [dif_neg lt]
  refine (Fld.Lev.IU_le_ker_iff (i := k)).1 (fun μ m => 𝒱.σ.ker.ge <| Ideal.mem_sup_left <| Ideal.mem_sup_right <| Ideal.mem_map_of_mem _ <| Ideal.mem_sup_right <|
    Ideal.mem_iSup_of_mem k <| Ideal.mem_iSup_of_mem (Fin.le_def.2 (not_lt.1 lt)) m) _ (by split_ifs <;> simp [m])

include o in
theorem off (d : ContinuationLifting.Div 𝒱.𝔱 y) (nle : ¬ y ≤ 𝒜.AugmentationIdealModP.map 𝒱.f) : 𝒱.σ.Off (j + 1) ((𝒱.image y).comap 𝒱.σ.π) := fun le => nle <| by
  have := d.prime
  have := Ideal.map_isPrime_of_surjective o.onto (o.ker.trans_le d.le)
  rw [o.image_eq d.le, Ideal.map_le_iff_le_comap, Fld.Lev.bdry, Ideal.IsPrime.prod_le inferInstance] at le
  obtain ⟨I, hI, le⟩ := le
  obtain ⟨l, hl⟩ : ∃ l : Fin j, ¬ (l.castSucc ∈ I ↔ l.succ ∈ I) := not_forall.1 fun h => by
    have (i : Fin (j + 1)) : i ∈ I ↔ 0 ∈ I := i.induction .rfl fun i => (h i).symm.trans
    obtain ⟨a, c⟩ := (Finset.mem_filter.1 hI).2
    obtain ⟨k, m⟩ := Finset.nonempty_of_ne_empty a
    exact c (Finset.eq_univ_of_forall fun i => (this i).2 ((this k).1 m))
  obtain ⟨a, m, d1, d2⟩ := o.exists_tail sp (l.castLE j.2.le)
  have e : head S (j + 1) (n + 2) (S.torusElementOfFamily (fun _ => I) a) = fun i => if ∃ h, ⟨i.1, h⟩ ∈ I then a else 1 := funext fun i => by
    rw [Sh.head_apply, S.torusElementOfFamily_const]; by_cases h : i.1 < j + 1 <;> simp only [h, ↓reduceDIte, exists_true_left, IsEmpty.exists_iff, if_false]
  have mem := le (Ideal.subset_span ⟨_, ⟨a, m, rfl⟩, rfl⟩)
  simp only [Ideal.mem_comap, map_sub, map_one, ← Pt.coe_chr, Pt.chr_pull, e] at mem
  obtain ⟨w, mw, ew⟩ := (Ideal.mem_map_iff_of_surjective _ o.onto).1 mem
  have nm : (l.castLE j.is_le).succ ∉ {i | i = 0 ∨ j < i} := fun h => Or.elim h (Fin.succ_ne_zero _) fun h => Nat.not_lt.2 l.2 (Fin.lt_def.1 h)
  rw [ContinuationLifting.I0_eq]
  refine div_le 𝒱.coord nm (ContinuationLifting.𝔱_eq 𝒱 ▸ d) mw fun C _ g hg => ?_
  obtain ⟨g, rfl⟩ : ∃ g' : o.R →+* C, g'.comp o.q = g := by
    refine ⟨o.q.liftOfSurjective o.onto ⟨g, ?_⟩, RingHom.liftOfRightInverse_comp ..⟩
    rw [o.ker, ContinuationLifting.𝔱_eq, Ideal.span_le, Set.image_subset_iff]; exact fun i m => hg i (ne_of_mem_of_not_mem m nm)
  have iff (t) : (o.x.map g).chr t = 1 ↔ g (o.x.chr t - 1) = 0 := by rw [map_sub, map_one, sub_eq_zero, Units.ext_iff]; rfl
  have dv {x y} (d : x ∣ y) (z : g x = 0) : g y = 0 := zero_dvd_iff.1 (z ▸ map_dvd g d)
  rw [RingHom.comp_apply, ew]
  refine (iff _).symm.trans <| (family_iff _ (l.castLE j.2.le) ((iff _).2 ?_) (fun k ne => (iff _).2 (dv (d2 k) ?_)) _ ?_).trans <| (iff _).trans ⟨dv d1, dv (d2 _)⟩
  · simp [(𝒜.isLocPt.torus_det 𝒱.σ.deep o.torus).2 a m]
  · induction k using Fin.lastCases with
    | last => rw [o.t_zero j.le_last, map_zero]
    | cast k => exact hg k.succ fun e => ne (Fin.succ_inj.1 e ▸ rfl)
  exact fun h => hl ⟨fun m => (h.1 ⟨l.castSucc.2, m⟩).2, fun m => (h.2 ⟨l.succ.2, m⟩).2⟩

end OmegaModPData
end ArtinAllFields.EisensteinContinuation₃.CrossingDeformations
