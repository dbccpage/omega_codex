import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.SphericalForms
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremsDescent
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.b1_b91
open ArtinGalois.Aut

variable {F : Type} [Field F] [NumberField F]

def satakeParams (f : RamanujanSelberg.Form F) (v : RamanujanSelberg.Pl F) : Multiset ℂ := if h : ∃ a, RamanujanSelberg.Sat v f.φ a then h.choose else 0

theorem satakeParams_eq {f : RamanujanSelberg.Form F} {v : RamanujanSelberg.Pl F} {a : Multiset ℂ} (h : RamanujanSelberg.Sat v f.φ a) : satakeParams f v = a := by
  rw [satakeParams, dif_pos ⟨a, h⟩]
  exact ArtinGaloisProofs.e_tw.sat_unique f.cusp.ne (Exists.choose_spec ⟨a, h⟩) h

theorem satakeParams_sat {f : RamanujanSelberg.Form F} {v : RamanujanSelberg.Pl F} (h : ∃ a, RamanujanSelberg.Sat v f.φ a) : RamanujanSelberg.Sat v f.φ (satakeParams f v) := by
  obtain ⟨a, ha⟩ := h
  rwa [satakeParams_eq ha]

abbrev AlmostSphericalForm (F : Type) [Field F] [NumberField F] := {f : RamanujanSelberg.Form F // Sph f.φ}

instance formSetoid : Setoid (AlmostSphericalForm F) where
  r f g := ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, satakeParams f.1 v = satakeParams g.1 v
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl, fun h => h.mono fun _ e => e.symm,
    fun h h' => (h.and h').mono fun _ e => e.1.trans e.2⟩

theorem rank_eq_of_equiv₂ {f g : AlmostSphericalForm F} (h : f ≈ g) : f.1.n = g.1.n := by
  obtain ⟨v, e, hf, hg⟩ := ((h : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, satakeParams f.1 v = satakeParams g.1 v).and (f.2.and g.2)).exists
  have a := (satakeParams_sat hf).1
  have b := (satakeParams_sat hg).1
  rw [e] at a
  exact a.symm.trans b

theorem link (f : RamanujanSelberg.Form F) : ∃ π : AutomorphicRepresentationsGL.Cusp F (Fin f.n), π.Unitary ∧
    ∀ v a, RamanujanSelberg.Sat v f.φ a → (π.loc v).Sph ∧ RamanujanSelberg.satR π v = a := by
  obtain ⟨π, hU, hL⟩ := RamanujanSelberg.down F f
  exact ⟨π, hU, fun v a h => (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F f.n f.φ π v hL).1 a h⟩

theorem exists_full (f : AlmostSphericalForm F) : ∃ g : AlmostSphericalForm F, g ≈ f ∧
    ∀ (h : AlmostSphericalForm F), h ≈ f → ∀ v a, RamanujanSelberg.Sat v h.1.φ a → RamanujanSelberg.Sat v g.1.φ a := by
  obtain ⟨π, hU, hπ⟩ := link f.1
  obtain ⟨g, hn, hg, -⟩ := RamanujanSelberg.up F ⟨⟨f.1.n, π⟩, f.1.pos, hU⟩
  have ae : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∃ a, RamanujanSelberg.Sat v f.1.φ a ∧ RamanujanSelberg.Sat v g.φ a := by
    filter_upwards [f.2] with v ⟨a, ha⟩
    obtain ⟨h1, h2⟩ := hπ v a ha
    exact ⟨a, ha, h2 ▸ hg v h1⟩
  refine ⟨⟨g, ae.mono fun v ⟨a, _, h⟩ => ⟨a, h⟩⟩, ae.mono fun v ⟨a, h1, h2⟩ => ?_, fun h hh v a ha => ?_⟩
  · rw [satakeParams_eq h1, satakeParams_eq h2]
  · have en := rank_eq_of_equiv₂ hh
    obtain ⟨⟨n, pos, φ, cusp⟩, hs⟩ := h
    dsimp only at en
    subst en
    obtain ⟨π', -, hπ'⟩ := link ⟨f.1.n, pos, φ, cusp⟩
    have e : ∀ᶠ u : RamanujanSelberg.Pl F in cofinite, RamanujanSelberg.satR π' u = RamanujanSelberg.satR π u := by
      filter_upwards [(hh : ∀ᶠ u : RamanujanSelberg.Pl F in cofinite, _ = _), f.2, hs] with u e hu hu'
      rw [(hπ' u _ (satakeParams_sat (f := ⟨f.1.n, pos, φ, cusp⟩) hu')).2, (hπ u _ (satakeParams_sat hu)).2]
      exact e
    obtain ⟨-, hsph, hsat⟩ := RamanujanSelberg.strongMultiplicityOneSatake_holds F f.1.n π' π f.1.pos e v
    obtain ⟨h1, h2⟩ := hπ' v a ha
    have := hg v (hsph.1 h1)
    rwa [← hsat, h2] at this

abbrev Cl (F : Type) [Field F] [NumberField F] := Quotient (formSetoid (F := F))

def mk (f : RamanujanSelberg.Form F) (h : Sph f.φ) : Cl F := Quotient.mk _ ⟨f, h⟩

def Cl.rep (c : Cl F) : AlmostSphericalForm F := (exists_full c.out).choose

theorem rep_mk (c : Cl F) : Quotient.mk _ c.rep = c :=
  (Quotient.sound (exists_full c.out).choose_spec.1).trans c.out_eq

def Cl.n (c : Cl F) : ℕ := c.rep.1.n
def Good (c : Cl F) (v : RamanujanSelberg.Pl F) : Prop := ∃ a, RamanujanSelberg.Sat v c.rep.1.φ a
def par (c : Cl F) (v : RamanujanSelberg.Pl F) : Multiset ℂ := satakeParams c.rep.1 v

theorem good_ae (c : Cl F) : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, Good c v := c.rep.2

theorem par_card {c : Cl F} {v : RamanujanSelberg.Pl F} (h : Good c v) : (par c v).card = c.n := (satakeParams_sat h).1

theorem cl_n_pos (c : Cl F) : 0 < c.n := c.rep.1.pos

theorem cl_ext {c d : Cl F} (h : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, par c v = par d v) : c = d := by
  rw [← rep_mk c, ← rep_mk d]
  exact Quotient.sound h

theorem mk_sat {f : RamanujanSelberg.Form F} (hf : Sph f.φ) {v : RamanujanSelberg.Pl F} {a : Multiset ℂ} (h : RamanujanSelberg.Sat v f.φ a) :
    Good (mk f hf) v ∧ par (mk f hf) v = a := by
  have e := (exists_full (mk f hf).out).choose_spec.2 ⟨f, hf⟩
    (Quotient.exact (mk f hf).out_eq.symm) v a h
  exact ⟨⟨a, e⟩, satakeParams_eq e⟩

theorem satake_good_and_param_eq_of_mem_span {f : RamanujanSelberg.Form F} (hf : Sph f.φ) {v : RamanujanSelberg.Pl F} {ψ : RamanujanSelberg.G F f.n → ℂ} {a : Multiset ℂ}
    (hψ : ψ ∈ SatakeSpan f.φ) (h0 : ψ ≠ 0) (h : RamanujanSelberg.Sat v ψ a) : Good (mk f hf) v ∧ par (mk f hf) v = a := by
  obtain ⟨φ', hc, hv, hu⟩ := exists_spherical_cuspForm_of_mem_span hψ h0 h
  let g : RamanujanSelberg.Form F := ⟨f.n, f.pos, φ', hc⟩
  have hg : Sph g.φ := (hu.and hf).mono fun u ⟨a, b, hb⟩ => ⟨b, a b hb⟩
  have e : mk g hg = mk f hf := Quotient.sound ((hu.and hf).mono fun u ⟨a, b, hb⟩ => by
    rw [satakeParams_eq (f := g) (a b hb), satakeParams_eq hb])
  exact e ▸ mk_sat (f := g) hg hv

def P (M : Multiset (Cl F)) (v : RamanujanSelberg.Pl F) : Multiset ℂ := (M.map (par · v)).sum
def GoodM (M : Multiset (Cl F)) (v : RamanujanSelberg.Pl F) : Prop := ∀ c ∈ M, Good c v

theorem eventually_good_multiset (M : Multiset (Cl F)) : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, GoodM M v := by
  have : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ c ∈ M.toFinset, Good c v :=
    (eventually_all_finset _).2 fun c _ => good_ae c
  exact this.mono fun v h c hc => h c (Multiset.mem_toFinset.2 hc)

theorem P_add (M M' : Multiset (Cl F)) (v : RamanujanSelberg.Pl F) : P (M + M') v = P M v + P M' v := by simp [P]

theorem P_bind {α : Type} (A : Multiset α) (M : α → Multiset (Cl F)) (v : RamanujanSelberg.Pl F) :
    P (A.bind M) v = A.bind fun x => P (M x) v := by
  induction A using Multiset.induction_on with
  | empty => simp [P]
  | cons a A ih => simp only [Multiset.cons_bind, P_add, ih]

theorem P_eq_bind (M : Multiset (Cl F)) (v : RamanujanSelberg.Pl F) : P M v = M.bind (par · v) := by
  simp [P, Multiset.bind, Multiset.join]

def cls (S : RamanujanSelberg.RealIsobaricSum F) (h : ∀ i, Sph (S.f i).φ) : Multiset (Cl F) :=
  Finset.univ.val.map fun i => mk (S.f i) (h i)

theorem uni_zero (S : RamanujanSelberg.RealIsobaricSum F) (hU : S.Unitary) (v : RamanujanSelberg.Pl F) (b : Fin S.r → Multiset ℂ) :
    (∑ i, (b i).map fun z : ℂ => z * ((RamanujanSelberg.q v ^ (-S.x i) : ℝ) : ℂ)) = ∑ i, b i :=
  Finset.sum_congr rfl fun i _ => by rw [show S.x i = 0 from hU i]; simp

theorem sum_eq_P (S : RamanujanSelberg.RealIsobaricSum F) (h : ∀ i, Sph (S.f i).φ) (v : RamanujanSelberg.Pl F) :
    P (cls S h) v = ∑ i, par (mk (S.f i) (h i)) v := by
  unfold P cls
  rw [Multiset.map_map]; rfl

theorem good_and_param_class_of_sumSatake {S : RamanujanSelberg.RealIsobaricSum F} (hU : S.Unitary) (h : ∀ i, Sph (S.f i).φ) {v : RamanujanSelberg.Pl F} {a : Multiset ℂ}
    (hs : IsobaricHasSatakeParameter S v a) : GoodM (cls S h) v ∧ P (cls S h) v = a := by
  obtain ⟨b, hb, rfl⟩ := hs
  have key : ∀ i, Good (mk (S.f i) (h i)) v ∧ par (mk (S.f i) (h i)) v = b i := fun i => by
    obtain ⟨ψ, h1, h2, h3⟩ := hb i
    exact satake_good_and_param_eq_of_mem_span (h i) h1 h2 h3
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hc
    exact (key i).1
  · rw [sum_eq_P, uni_zero S hU]
    exact Finset.sum_congr rfl fun i _ => (key i).2

theorem spherical_of_eventually_sumSatake {S : RamanujanSelberg.RealIsobaricSum F} (h : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∃ a, IsobaricHasSatakeParameter S v a) (i : Fin S.r) :
    Sph (S.f i).φ := by
  by_contra hn
  have hbot : SatakeSpan (S.f i).φ = ⊥ := Submodule.span_eq_bot.2 fun ψ hψ => absurd hψ.1 hn
  obtain ⟨v, a, b, hb, -⟩ := h.exists
  obtain ⟨ψ, h1, h2, -⟩ := hb i
  exact h2 (by rwa [hbot, Submodule.mem_bot] at h1)

theorem sumSatake_of_satake {S : RamanujanSelberg.RealIsobaricSum F} {v : RamanujanSelberg.Pl F} {a : Multiset ℂ} (hs : S.HasIsobaricSatakeParameters v a)
    (h : ∀ i, ∀ᶠ u : RamanujanSelberg.Pl F in cofinite, ∃ b, RamanujanSelberg.Sat u (S.f i).φ b) : IsobaricHasSatakeParameter S v a := by
  obtain ⟨b, hb, rfl⟩ := hs
  exact ⟨b, fun i => ⟨_, Submodule.subset_span ⟨h i, (S.f i).cusp, Eventually.of_forall fun _ _ h => h⟩,
    (S.f i).cusp.ne, hb i⟩, rfl⟩

theorem cls_sat {S : RamanujanSelberg.RealIsobaricSum F} (hU : S.Unitary) (h : ∀ i, Sph (S.f i).φ) {v : RamanujanSelberg.Pl F} {a : Multiset ℂ}
    (hs : S.HasIsobaricSatakeParameters v a) : GoodM (cls S h) v ∧ P (cls S h) v = a := good_and_param_class_of_sumSatake hU h (sumSatake_of_satake hs h)

def toIsobaricSum (M : Multiset (Cl F)) : RamanujanSelberg.RealIsobaricSum F where
  r := M.toList.length
  f i := (M.toList.get i).rep.1
  x _ := 0

theorem toIsobaricSum_cls (M : Multiset (Cl F)) : cls (toIsobaricSum M) (fun i => (M.toList.get i).rep.2) = M := by
  have e : cls (toIsobaricSum M) (fun i => (M.toList.get i).rep.2) =
      (Finset.univ : Finset (Fin M.toList.length)).val.map M.toList.get :=
    Multiset.map_congr rfl fun i _ => rep_mk _
  rw [e, Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

theorem sumSatake_toIsobaricSum {M : Multiset (Cl F)} {v : RamanujanSelberg.Pl F} (h : GoodM M v) : IsobaricHasSatakeParameter (toIsobaricSum M) v (P M v) := by
  have hb : ∀ i, RamanujanSelberg.Sat v (((toIsobaricSum M).f i).φ) (par (M.toList.get i) v) := fun i =>
    satakeParams_sat (h _ (Multiset.mem_toList.1 (M.toList.get_mem i)))
  obtain ⟨-, e⟩ := cls_sat (S := toIsobaricSum M) (fun _ => rfl) (fun i => (M.toList.get i).rep.2)
    (v := v) ⟨_, hb, rfl⟩
  rw [toIsobaricSum_cls] at e
  rw [e]
  exact sumSatake_of_satake ⟨_, hb, rfl⟩ fun i => (M.toList.get i).rep.2

theorem strong_multiplicity_one_multiset {K : CharactersWithLocalConditions.Fld} [NumberField K] (hs : ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂) (M M' : Multiset (Cl K))
    (h : ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, P M v = P M' v) : M = M' := by
  obtain ⟨e, he⟩ := hs K (toIsobaricSum M) (toIsobaricSum M') (fun _ => rfl) (fun _ => rfl)
    (fun i => (M.toList.get i).rep.2) (fun i => (M'.toList.get i).rep.2) (by
      filter_upwards [eventually_good_multiset M, eventually_good_multiset M', h] with v a b e c
      exact ⟨fun hc => by
          rw [← (good_and_param_class_of_sumSatake (fun _ => rfl) (fun i => (M.toList.get i).rep.2) hc).2, toIsobaricSum_cls, e]
          exact sumSatake_toIsobaricSum b, fun hc => by
          rw [← (good_and_param_class_of_sumSatake (fun _ => rfl) (fun i => (M'.toList.get i).rep.2) hc).2, toIsobaricSum_cls, ← e]
          exact sumSatake_toIsobaricSum a⟩)
  have key : ∀ i, M.toList.get i = M'.toList.get (e i) := fun i => by
    refine cl_ext ?_
    filter_upwards [good_ae (M.toList.get i), (he i).2.2] with v hv hv'
    exact (satakeParams_eq (f := (M'.toList.get (e i)).rep.1) ((hv' _).1 (satakeParams_sat hv))).symm
  conv_lhs => rw [← Multiset.coe_toList M, ← List.ofFn_get M.toList, ← Fin.univ_val_map]
  conv_rhs => rw [← Multiset.coe_toList M', ← List.ofFn_get M'.toList, ← Fin.univ_val_map]
  let e' : Fin M.toList.length ≃ Fin M'.toList.length := e
  rw [show M.toList.get = M'.toList.get ∘ e' from funext key, ← Multiset.map_map,
    ← Finset.map_univ_equiv e']
  rfl

end ArtinGaloisProofs.b1_b91
