import Gln.Functoriality.Statements.Assembly.LocalLanglands.Tempered
import Gln.Functoriality.Statements.Assembly.LocalLanglands.TransposeInverse
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.GaloisUniqueness
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.EssentiallySquareIntegrable
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.HarrisTaylorCharacterisation
import Gln.Functoriality.Statements.LocalFields.Transport.Integrability
import Gln.Functoriality.Statements.LocalFields.Transport.HarrisTaylor
namespace LocalCorrespondence
theorem htS (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : HarrisTaylorCorrespondence :=
  have K := Fin1.parameterFacts_holds dic
  have e := essSquareIntegrableIffRec_of_genericInducedData generic_induced_data_holds (MOD_of_supercuspidalCorrespondenceExists S) Fin0.modelNonempty_holds dic.sp dic.sum (harmonicS S)
  htOf (rrS S) (Fin1.exR dic (rrS S)) (MOD_of_supercuspidalCorrespondenceExists S) Fin0.modelNonempty_holds dic.iso (Fin0.artin_reciprocity_aux_holds dic.ov) (Fin1.second_epsilon_factor_property dic) (Fin1.first_local_langlands_property dic) (Fin1.second_local_langlands_property dic)
    (hta K e (furtherS S))
    (htb generic_induced_data_holds K (MOD_of_supercuspidalCorrespondenceExists S) Fin0.modelNonempty_holds dic.iso dic.flat dic.sp dic.ten dic.le galoisLFactorsDetermineParameter_holds e (furtherS S) checks.2.2.2.2 local_langlands_aux_statement_holds)
    (htf K (Fin1.exR dic (rrS S)) e (furtherS S) (hta K e (furtherS S))) local_langlands_aux_statement_holds K
theorem harrisTaylor_of_supercuspidal_correspondence (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : LocalLanglandsLocalField.HarrisTaylorLocalFields :=
  have l := LocalFieldTransport.tl LocalFieldTransport.tm LocalFieldTransport.ti Fin1.aux_term_four
  have f := LocalFieldTransport.tfa LocalFieldTransport.ti l LocalFieldTransport.tq (LocalFieldTransport.lp_transport_of_irreducibleTransport LocalFieldTransport.ti)
  LocalFieldTransport.htK (htS S) (LocalFieldTransport.existenceProperty LocalFieldTransport.fieldIso_preserves_valuation LocalFieldTransport.fieldIsoExtendsToWeilGroup_holds checks.1) LocalFieldTransport.tw LocalFieldTransport.ti LocalFieldTransport.tm LocalFieldTransport.tx LocalFieldTransport.pa (LocalFieldTransport.pe LocalFieldTransport.tw LocalFieldTransport.ti LocalFieldTransport.tm l)
    (LocalFieldTransport.pi LocalFieldTransport.tw LocalFieldTransport.ti LocalFieldTransport.tm LocalFieldTransport.tx) (LocalFieldTransport.auxCondition LocalFieldTransport.tw LocalFieldTransport.ti) (LocalFieldTransport.plb LocalFieldTransport.tw LocalFieldTransport.ti LocalFieldTransport.tm l LocalFieldTransport.tq) f
    (LocalFieldTransport.first_clause_transport LocalFieldTransport.tw LocalFieldTransport.ti) (LocalFieldTransport.php LocalFieldTransport.tw LocalFieldTransport.ti LocalFieldTransport.tm f)
end LocalCorrespondence
