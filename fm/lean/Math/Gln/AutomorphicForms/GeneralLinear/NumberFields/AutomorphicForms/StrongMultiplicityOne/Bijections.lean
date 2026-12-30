import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.BijectionsStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Twists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Assembly.Frames.BaseChangeFrame
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.Eigenforms
open NumberField Filter RamanujanSelberg Matrix
noncomputable section
namespace GeneralLinearForms.MultOne
open GeneralLinearForms.Reciprocity GeneralLinearForms.Main.Top
variable {K : Type} [Field K] [NumberField K]

theorem parameters {L : GaussianFoundations.Lin} [GaussianFoundations.World L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} (Λ : LanglandsGroupTheory.Labels N K)
    (hs : ∀ n, 0 < n → Strong K n) (h : ModelCorollaries.Statement.TheoremB Λ) : Parameters Λ := by
  intro n hn
  have := s_Ra_adelesLocallyCompact K
  have := (numberFieldPlaces_residueCard_holds K).2.1
  have S := sys hn (hs n hn)
  obtain ⟨e, he⟩ := h n hn
  have a : ∀ f : FormsOfAllRanks.Statement.Eigenform n K, ∃ π : CuspRep K n, π.Has (FormsAsCovers.Statement.params f) := fun f => by
    obtain ⟨⟨m, hm, φ, c⟩, p⟩ := (LanglandsGroupStatements.s_eig K).2 n hn (Link.ofReleaseK f)
    obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (Link.ofReleaseK f).S
    obtain rfl : n = m := by simpa [LanglandsGroupStatements.EigenformK.params] using (p v hv).1
    have s : ∀ᶠ v in cofinite, Sat v φ (FormsAsCovers.Statement.params f v) := (Finset.eventually_cofinite_notMem _).mono p
    exact ⟨⟨_, φ, ((hs _ hn φ c).2.2.2 ⟨c, s.mono fun v h => ⟨_, h⟩⟩).1, rfl⟩, φ, self_mem c, s⟩
  choose r hr using a
  have b : ∀ (π : CuspRep K n) α, π.Has α → ∃ f, r f = π ∧ FormsAsCovers.Statement.params f =ᶠ[cofinite] α := by
    rintro π α ⟨φ, m, s⟩
    have c : IsCuspForm φ := by obtain ⟨ψ, -, e⟩ := π.2; exact (e ▸ m : φ ∈ generatedCuspForms ψ).1
    obtain ⟨F, hF⟩ := (LanglandsGroupStatements.s_eig K).1 ⟨n, hn, φ, c⟩ (eventually_cofinite.1 s).toFinset α fun v hv => by simpa using hv
    have : FormsAsCovers.Statement.params (Link.toReleaseK F) =ᶠ[cofinite] α := (Finset.eventually_cofinite_notMem _).mono hF
    exact ⟨_, ((S _).2 π _ α (hr _) ⟨φ, m, s⟩).2 this, this⟩
  let r' : ModelCorollaries.Statement.Cuspidals K n → CuspRep K n := Quot.lift r fun f g h => ((S _).2 _ _ _ (hr f) (hr g)).2 h
  have bij : Function.Bijective r' := ⟨by
    rintro ⟨f⟩ ⟨g⟩ h
    exact Quot.sound (((S _).2 _ _ _ (hr f) (hr g)).1 h), fun π => let ⟨α, h⟩ := (S π).1; let ⟨f, hf, _⟩ := b π α h; ⟨Quot.mk _ f, hf⟩⟩
  refine ⟨(Equiv.ofBijective r' bij).symm.trans e, fun π α ρ h => ?_⟩
  obtain ⟨f, rfl, x⟩ := b π α h
  have y : (Equiv.ofBijective r' bij).symm (r f) = Quot.mk _ f := (Equiv.symm_apply_eq _).2 rfl
  rw [Equiv.trans_apply, y]
  refine (he f ρ).trans (eventually_congr (x.mono fun v hv => ?_))
  rw [hv]

theorem same_iff (hs : ∀ n, 0 < n → Strong K n) (f g : Form K) (hf : ∀ᶠ v in cofinite, ∃ a, Sat v f.φ a) (hg : ∀ᶠ v in cofinite, ∃ a, Sat v g.φ a) :
    (∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ Sat v g.φ a) ↔ (⟨_, generatedCuspForms f.φ⟩ : Σ m, Set (G K m → ℂ)) = ⟨_, generatedCuspForms g.φ⟩ := by
  have := (numberFieldPlaces_residueCard_holds K).2.1
  obtain ⟨n, hn, φ, c⟩ := f
  obtain ⟨m, hm, ψ, c'⟩ := g
  by_cases e : n = m
  · subst e
    rw [Sigma.mk.inj_iff, heq_iff_eq, and_iff_right rfl]
    exact ((hs n hn φ c).2.2.2 ⟨c, hf⟩).2 ψ ⟨c', hg⟩
  · refine iff_of_false (fun h => ?_) fun h => e (congrArg Sigma.fst h)
    obtain ⟨v, a, h1, h2⟩ := h.exists
    exact e (h1.1.symm.trans h2.1)

theorem repClasses {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ} {j : PadicAlgCl ℓ ≃+* ℂ} (hs : ∀ n, 0 < n → Strong K n) (h : Bijection K j) {P Q} (c : Classes (K := K) (d := d) j P Q) :
    RepClasses j P Q := by
  have : (fun x y : Sums K d P => x.1.2 =ᶠ[cofinite] y.1.2) = fun x y => IsSameIsobaricSum x.1.1 y.1.1 := by
    funext ⟨⟨Y, β⟩, ⟨s, _⟩, _⟩ ⟨⟨Y', β'⟩, ⟨s', _⟩, _⟩
    have g := fun i i' => same_iff hs (Y.f i) (Y'.f i') (s.mono fun v ⟨b, hb, _⟩ => ⟨_, hb i⟩) (s'.mono fun v ⟨b, hb, _⟩ => ⟨_, hb i'⟩)
    refine propext ⟨fun x => ?_, fun ⟨e, he⟩ => ?_⟩
    · obtain ⟨e, he⟩ := h.members Y Y' β (by filter_upwards [x, s, s'] with v h1 h2 h3 using ⟨h2, (show β v = β' v from h1) ▸ h3⟩)
      exact ⟨e, fun i => ⟨(he i).1, (g _ _).1 (he i).2⟩⟩
    · filter_upwards [s, s', eventually_all.2 fun i => (g _ _).2 (he i).2] with v ⟨b, hb, e1⟩ ⟨b', hb', e2⟩ h3
      refine e1.trans (Eq.trans ?_ e2.symm)
      refine Fintype.sum_equiv e _ _ fun i => ?_
      obtain ⟨a, h1, h2⟩ := h3 i
      rw [(he i).1, satake_uniqueness K _ v _ _ (hb i) h1, satake_uniqueness K _ v _ _ (hb' _) h2]
  unfold RepClasses
  rw [← this]
  exact c

theorem bijections (hs : ∀ n, 0 < n → Strong K n) (h1 : Link.Corollaries K) (h2 : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : PadicAlgCl ℓ ≃+* ℂ), Bijection K j) : Bijections K :=
  have := s_Ra_adelesLocallyCompact K
  ⟨fun n hn => sys hn (hs n hn), fun L _ _ Θ Z N a b => ⟨(h1.group L Θ Z N a b).1, fun Λ => parameters Λ hs ((h1.group L Θ Z N a b).2 Λ).1⟩,
    fun ℓ _ j d => ⟨repClasses hs (h2 ℓ j) ((h2 ℓ j).cuspidal d), repClasses hs (h2 ℓ j) ((h2 ℓ j).isobaric d)⟩⟩
end GeneralLinearForms.MultOne
