import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.LocalCharacterPolydisc
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.GenericComponentSpan
noncomputable section
namespace ArtinAllFields.EF.Sh.AutomorphicLocus.LocusPaths
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O B R : Type} [CommRing O] [IsScal p O] [CommRing B] [CommRing R]
  {v : F.Prime}

theorem mem_of_basis (b : LocBasis v) {H : Subgroup (Dec v)} (c : IsClosed (H : Set (Dec v))) (hg : ∀ i, b.g i ∈ H)
    (ht : ∀ g : Dec v, ↑g ∈ Tors v → g ∈ H) (g) : g ∈ H :=
  have : CompactSpace (Dec v) := isCompact_iff_compactSpace.1 (show IsClosed (Dec v : Set F.G) from v.place.isClosed_D.preimage continuous_subtype_val).isCompact
  Det.mem_of_dual b.l b.g b.dual c hg (fun g h => ht g ((b.tors g).2 h)) g

theorem comp_ext [IsNoetherianRing B] (b : LocBasis v) {t} {c c' : Dec v → El n B} (h : RankInduction₂.IsHom t c) (h' : RankInduction₂.IsHom t c') (hg : ∀ i, c (b.g i) = c' (b.g i))
    (ht : ∀ g : Dec v, ↑g ∈ Tors v → c g = c' g) (g) : c g = c' g := by
  refine mem_of_basis b (H := (RankInduction₂.Rep.toHom h).eqLocus (RankInduction₂.Rep.toHom h')) ?_ hg ht g
  convert isClosed_iInter fun a => (h.cont a).isClosed_eq (h'.cont a)
  ext g
  simp only [Set.mem_iInter, Set.mem_setOf]
  change c g = c' g ↔ _
  exact ⟨fun e a => by rw [e], fun e => by rw [← RankInduction₂.Rep.of_val (c g)]; simp only [e, RankInduction₂.Rep.of_val]⟩

theorem char_mul {α β : Dec v → B} (a : RankInduction₂.IsChar α) (b : RankInduction₂.IsChar β) : RankInduction₂.IsChar fun g => α g * β g :=
  ⟨fun g h => by rw [a.mul, b.mul]; ring, a.cont.mul b.cont, fun g h => by rw [a.tors g h, b.tors g h, one_mul]⟩

theorem eps_tors {g} (h : g ∈ Tors v) : F.ε g = 1 := by
  obtain ⟨c, hc, -, -, z, -⟩ := F.exists_cyc
  obtain ⟨m, m0, e⟩ := h.2.exists_pow_eq_one
  replace e := congrArg (Cl.map (show v.D ≤ F.G from inf_le_right) (Set.subset_univ (wildLev F).set)) e
  rw [map_pow, Cl.map_cl _ _ (show g.1 ∈ v.D from ⟨h.1, g.2⟩), cl_coe, ← map_pow, map_one] at e
  have k : c (g ^ m) = m • c g := map_pow (MonoidHom.mk' (fun g => Multiplicative.ofAdd (c g)) (hc (wildLev F)).1) g m
  rw [(hc (wildLev F)).2 _ ((QuotientGroup.eq_one_iff _).1 e)] at k
  exact (z g).1 (by simpa [m0.ne'] using k.symm)

theorem char_epow [Algebra O B] [IsLocalRing B] (hp : (p : B) ∈ maximalIdeal B) (h : ℤ) : RankInduction₂.IsChar fun g : Dec v => (epow O g.1 h : B) :=
  ⟨fun _ _ => by simp [epow, mul_zpow], IsCont.padic hp ((algebraMap O B).comp (padicIntHom p O))
    (Units.continuous_val.comp (((ArtinSoluble.eps p).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).zpow h)), fun g t => by simp [epow, eps_tors t]⟩

variable [IsCNL B] (hp : (p : B) ∈ maximalIdeal B)
include hp

theorem exists_bin {x} (m : x ∈ maximalIdeal B) : ∃ s : ℤ_[p] → B, (IsCont B fun a => x * s a) ∧ x * s 0 = 0 ∧ x * s 1 = x ∧
    ∀ a b, x * s (a + b) = x * (s a + s b + x * s a * s b) := by
  obtain ⟨θ, c, o⟩ : ∃ θ : AddChar ℤ_[p] B, IsCont B θ ∧ θ 1 = 1 + x := by
    obtain ⟨χ, sm, val⟩ := RankInduction₂.Fr.exists_char hp (fun _ : Fin 1 => x) fun _ => m
    refine ⟨⟨fun a => χ (.ofAdd (Pi.single 0 a)), by simp, by simp [Pi.single_add]⟩, ?_, val 0⟩
    refine ((isCont_char_iff (χ := χ)).2 fun r => ?_).comp (continuous_ofAdd.comp (continuous_single (A := fun _ : Fin 1 => ℤ_[p]) 0))
    obtain ⟨U, hU⟩ := Iwasawa.AdicCont.of_sub_one_mem hp sm r
    exact Filter.mem_of_superset U.mem_nhds_one hU
  have d (a) : θ a - 1 ∈ Ideal.span {x} := PadicInt.denseRange_natCast.induction_on a ((c.sub (.const 1)).isClosed_mem _) fun k => by
    rw [← nsmul_one, θ.map_nsmul_eq_pow, o, Ideal.mem_span_singleton]
    simpa using sub_one_dvd_pow_sub_one (1 + x) k
  choose s hs using fun a => Ideal.mem_span_singleton.1 (d a)
  refine ⟨s, (c.sub (.const 1)).congr hs, by simp [← hs], by simp [← hs, o], fun a b => ?_⟩
  rw [← hs, θ.map_add_eq_mul, eq_add_of_sub_eq (hs a), eq_add_of_sub_eq (hs b)]; ring

theorem exists_pow {x} (m : x ∈ maximalIdeal B) (l : Dec v →ₜ* Multiplicative ℤ_[p]) :
    ∃ χ : Dec v → B, RankInduction₂.IsChar χ ∧ (∀ g, l g = 1 → χ g = 1) ∧ (∀ g, l g = .ofAdd 1 → χ g = 1 + x) ∧ ∀ g, ∃ s, χ g = 1 + x * s := by
  obtain ⟨s, c, z, o, add⟩ := exists_bin hp m
  exact ⟨fun g => 1 + x * s (l g).toAdd, ⟨fun g h => by rw [map_mul, toAdd_mul, add]; ring, .add (.const 1) (c.comp (continuous_toAdd.comp l.continuous)),
    fun g t => by simp [Pres.hom_tors l t, z]⟩, fun g e => by simp [e, z], fun g e => by simp [e, o], fun g => ⟨_, rfl⟩⟩

theorem exists_chr (b : LocBasis v) (x : _ → B) (m : ∀ i, x i ∈ maximalIdeal B) : ∃ χ : Dec v → B, RankInduction₂.IsChar χ ∧ ∀ i, χ (b.g i) = 1 + x i := by
  choose χ h z o _ using fun i => exists_pow hp (m i) (b.l i)
  refine ⟨fun g => ∏ i, χ i g, ⟨fun g k => by simp only [(h _).mul, Finset.prod_mul_distrib], .prod _ fun i _ => (h i).cont,
    fun g t => Finset.prod_eq_one fun i _ => (h i).tors g t⟩, fun i => ?_⟩
  exact (Fintype.prod_eq_single i fun k ne => z k _ (by simp [b.dual, ne])).trans (o i _ (by simp [b.dual]))

omit hp in
theorem chr_ext (b : LocBasis v) (f : B →+* R) {α β : Dec v → B} (c : IsCont B α) (mul : ∀ g h, f (α (g * h)) = f (α g) * f (α h))
    (t : ∀ g : Dec v, ↑g ∈ Tors v → α g = 1) (hβ : RankInduction₂.IsChar β) (e : ∀ i, f (α (b.g i)) = f (β (b.g i))) (g) : f (α g) = f (β g) := by
  have one := (b.tors 1).2 fun _ => map_one _
  refine mem_of_basis b (H := MonoidHom.eqLocus ⟨⟨fun g => f (α g), by simp [t 1 one]⟩, mul⟩ ⟨⟨fun g => f (β g), by simp [hβ.tors 1 one]⟩, by simp only [hβ.mul, map_mul, implies_true]⟩)
    ?_ e (fun g h => congrArg f ((t g h).trans (hβ.tors g h).symm)) g
  convert (c.sub hβ.cont).isClosed_mem (RingHom.ker f)
  exact Set.ext fun g => (RingHom.sub_mem_ker_iff f).symm

theorem exists_comp [IsDomain B] (b : LocBasis v) {t : Fin n → B} (t0 : ∀ j, t j ≠ 0) (tm : ∀ j, t j ∈ maximalIdeal B) (y : Dec v → Mat n B)
    (mul : ∀ g h, y (g * h) = triangularAlgebraMul t (y g) (y h)) (c : ∀ i k, IsCont B (y · i k)) (tors : ∀ g : Dec v, ↑g ∈ Tors v → y g = 1)
    (res : ∀ g, (y g).map (residue B) = 1) (x : _ → Fin n → B) :
    ∃ c : Dec v → El n B, RankInduction₂.IsHom t c ∧ (∀ g, (c g).y = y g) ∧ (∀ g : Dec v, ↑g ∈ Tors v → c g = 1) ∧ ∀ i j, (c (b.g i)).e j = x i j := by
  have cm (j) : IsCont B fun g => Gal.minor t j (y g) := IsCont.det fun i k => .mul (.const _) (c i k)
  choose α hα val using fun j => exists_chr hp b (fun i => Gal.minor t j (y (b.g i)) - 1 - t j * x i j) fun i =>
    sub_mem (by rw [← residue_eq_zero_iff, map_sub, Gal.map_minor, res]; simp) (Ideal.mul_mem_right _ _ (tm j))
  have ex (g j) : t j ∣ Gal.minor t j (y g) - α j g := Ideal.mem_span_singleton.1 <| Ideal.Quotient.eq.1 <|
    chr_ext b (Ideal.Quotient.mk (.span {t j})) (cm j) (fun g h => by simp [mul, minor_algebraMul_eq_mul_add_defect]) (fun g h => by simp [tors g h]) (hα j) (by simp [val]) g
  choose e he using ex
  have a (g j) : El.a t ⟨y g, e g⟩ j = α j g := by simp [El.a, ← he]
  have o (g : Dec v) (h : ↑g ∈ Tors v) : (⟨y g, e g⟩ : El n B) = 1 := El.ext_a t t0 (tors g h) fun j => by rw [a, (hα j).tors g h, a_one]
  refine ⟨fun g => ⟨y g, e g⟩, ⟨o 1 ((b.tors 1).2 fun _ => map_one _), fun g h => El.ext_a t t0 (mul g h) fun j => by rw [a_groupMul, a, a, a, (hα j).mul], ?_⟩,
    fun _ => rfl, o, fun i j => mul_left_cancel₀ (t0 j) (by rw [← he, val]; ring)⟩
  rintro (⟨i, k⟩ | j)
  · exact (c i k).sub (.const _)
  · exact .of_injective (LinearMap.mulLeft B (t j)) (mul_right_injective₀ (t0 j)) (((cm j).sub (hα j).cont).congr fun g => he g j)

end ArtinAllFields.EF.Sh.AutomorphicLocus.LocusPaths
